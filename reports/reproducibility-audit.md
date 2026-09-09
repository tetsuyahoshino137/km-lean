> Distribution note (2026-09-09): references below to bundled vendor trees describe the original working project. Those unused reference trees are omitted from this publication copy. See [distribution-notes.md](distribution-notes.md) and the fresh [publication validation](publication-validation.md).

# 再実行可能性の静的監査

2026-09-09。`scripts/build.sh`、`scripts/bootstrap-macos-arm64.sh`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`、`KM.lean`、`KM/MainProof.lean` とその local import closure、`Audit.lean`、同梱 Brouwer を確認した。**新環境 bootstrap、依存の再取得、全体 build は今回実行していない。** ファイル移動・削除、参照原稿の変更も行っていない。スクリプト二本は `bash -n` の構文検査に成功。

## 固定環境と手順

- `lean-toolchain` は `leanprover/lean4:v4.24.0`。`lakefile.toml` と manifest の直接 Mathlib revision はともに `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。
- manifest の9パッケージはすべて解決済みの40桁 commit hash を持つ。推移的依存の `inputRev` に main/master があっても、現在の `rev` は固定済み。再実行時に manifest を保持することが前提。
- bootstrap は macOS arm64 専用。公式 Lean 4.24.0 配布 archive を固定 URL から取得し、記録済み SHA-256 `17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf` で検査してから展開し、`lake exe cache get` を呼ぶ。既存の該当 lean 実行ファイルがある場合は archive の再取得・再検査を省く。
- 新環境には network、git、curl、shasum、zstd 対応 tar 等が必要。現環境では固定配布物の取得・検査・展開・依存取得を個別に実行した記録があるが、この bootstrap 全体を空の新環境で通した記録はない。静的確認からその成功を推定しない。
- build はプロジェクト直下へ移動し、同梱 `.tools/lean-4.24.0-darwin_aarch64/bin/lake` があれば PATH の先頭へ加える。なければ呼出環境の lake を使うため、他 OS 等では利用者が固定版 Lean/Lake を用意する必要がある。版をログ表示するが、不一致を独立の shell 条件で拒否する仕組みではない。
- `set -euo pipefail` により build / audit 失敗は tee の成功で隠れない。出力先は `logs/lean-version.log`, `logs/build.log`, `logs/axiom-and-assumption-audit.log`。同名ログは再実行で更新される。

## 統合入口と import

監査時点の `scripts/build.sh` は `lake build KM` に続き `lake env lean Audit.lean` を実行する。`Audit.lean` は `import KM` で読み込んだ環境の全 `KM.*` theorem を列挙し、再帰的公理を標準3公理に限定する。宣言の型も出力するが、明示仮定の数学的意味を自動的に解消する検査ではない。

**更新時点で `KM.lean` に `import KM.MainProof` が追加され、最終主定理と実 realization が標準入口に含まれた。** `Audit.lean` にも `KM.outcome_determinacy`、`KM.mainTheoremStatement_proved`、`KM.corollaryStatement_proved` の型・再帰的公理出力が追加された。初回静的監査で指摘した入口の不足は解消している。固定 Lake 4.24 の `LeanLibConfig` は既定 `roots=#[name]`, `globs=roots.map Glob.one` であり、この明示 import により対象に入る。親担当の `logs/main-proof-build3.log` は単体 build 成功（exit 0、7608 jobs、上記3宣言は標準3公理のみ）を記録する。**第18回の全統合 build / audit もexit 0で完了した。7612 jobs、全3,138定理の型・推移的公理を確認し、標準三公理のみ。**

追加後の import を静的に再帰走査したところ、`KM` の local closure は261モジュール、`KM.MainProof` は258モジュール、`Audit` は262モジュールで、いずれも欠けた `KM.*` / `FixedPointTheorems.*` ソースは0。すべて `KM.MainProof` と `KM.FeedbackRealization` を含む。MainProof closure の外部 import root は Mathlib のみ。Brouwer の必要な5ソースを使用し、`FixedPointTheorems.kakutani` と `vendor/pde-reference` は使用しない。この静的走査は新たな Lean build ではない。

## Brouwer の同梱物

取得元は [harfe/fixed-point-theorems-lean4 の固定 commit](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)。同梱 vendor の git HEAD と origin が、この commit / repository と一致することを read-only で確認した。vendor の実 `lean-toolchain` は4.32.0（vendor README の4.30.0表記とは異なる）。本プロジェクトの4.24.0への移植内容は `reports/brouwer.md` に記録されている。

`FixedPointTheorems/LICENSE` は Copyright (c) 2026 harfe を含む MIT 条項を保持し、vendor の LICENSE とバイト単位で同一。両 SHA-256 は `4a13a0903dfd7cde7c8558f9cf263c0a13cabc86a34a2a43410cbed517034dbf`。

実際の import はプロジェクト内 `FixedPointTheorems/` の5ファイルを指す。vendor と比較すると、`cubical_sperner_prep` の `Nat.not_lt_zero` 明示、`cubical_sperner` の有限全射 API・membership 簡約、`apply_cubical_sperner` の旧版数列定理引数調整だけが異なり、`brouwer` と `convex_homeos` は同一だった。記録された移植差分と整合する。これは外部 repository の将来更新を実行時に参照する構造ではない。Brouwer の数学と公理依存の既存実行結果は `reports/brouwer.md` を参照し、今回の静的検査と区別する。

## 絶対パス依存と判定

build/bootstrap の作業パスは `$0` から計算した project root 相対で、Lean archive・Mathlib cache・ログも project 内。対象ソースと import closure、設定ファイルに `/Users/…`、`/home/…`、`/tmp/…` 等への実行時依存、外部 `LEAN_PATH` の設定、absolute local package path、原稿の読込みによる証明生成は確認されなかった。原稿や report に記録された絶対パスは参照対象の識別であり、Lean build の入力パスではない。作業用 vendor reference / scratch / checks の存在も、import されない限り統合検証を増やさない。

固定版・同梱証明・相対パス・ライセンスの静的条件と、最終主定理を含む統合入口は整っている。主定理単体は上記 build3で成功し、第18回全統合監査も成功した。**移動先や完全に新しい環境での end-to-end 再現性は引き続き未実測**。本報告の静的確認は、新環境実行・全統合監査・数学的意味監査を代替しない。
