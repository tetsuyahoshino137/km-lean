# 実行検証記録

## 固定環境

Lean 4.24.0、Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。
`lake-manifest.json` で依存の版を固定。取得したLeanアーカイブもSHA-256を確認。
詳細は [environment.md](environment.md)、入力は [input-sha256.txt](input-sha256.txt)。
作業後に3入力のSHA-256を再計算し、初回記録との完全一致も実行確認した。
再計算結果は`input-sha256-rechecked.txt`。

## 実行した検査

プロジェクト直下で `bash scripts/build.sh` を実行した。
これは以下の処理を順に行い、いずれかが失敗すれば非零exitで終了する。

```sh
lake env lean --version
lake build KM
lake env lean Audit.lean
```

`logs/lean-version.log`、`logs/build.log`、`logs/axiom-and-assumption-audit.log` が
最新の統合結果。`logs/build-driver-*.log` は各回のdriver出力を保存した履歴。
個別モジュールの成功・失敗は `logs/*build*.log`、担当別の公理確認は `logs/*axioms*.log` に残る。
過去の型推論・API差分エラーのログは削除せず、成功した版と区別する。

統合対象は `KM.lean` のimport一覧が定める。開発途中の未統合ファイルを検証済みとは扱わない。
新規環境向けbootstrap全体の再実行は未実施であり、これを成功と報告しない。
第10回の統合検査はexit 0、1,342個のKM theorem宣言の型と推移的公理依存を出力し、標準3公理以外の依存がないことを確認した。
第11回の統合検査もexit 0、1,553個のKM theorem宣言について標準3公理のみを確認した。
記録は `logs/build-driver-eleventh.log`。第12回の統合検査もexit 0、1,704個のKM theorem宣言について標準3公理のみを確認した。
記録は `logs/build-driver-twelfth.log`。第13回の統合検査はexit 0、2,027個のKM theorem宣言に標準3公理のみを確認した。
記録は `logs/build-driver-thirteenth.log`。第14回の統合検査はexit 0、2,239個のKM theorem宣言について標準3公理のみを確認した。
記録は `logs/build-driver-fourteenth.log`。第14回にはactual scalar network、feedback全分布の漸近一致とN選択（PDE正則性入力付き）、実Gaussian generator、actual Du/Nの空間Holderまでを追加した。第15回もexit 0、2,438個のKM theorem宣言について標準3公理のみを確認した（`logs/build-driver-fifteenth.log`）。actual全時間古典解と全Holder評価、actualBNEからの条件付き極限橋まで含む。以降の追加は個別ログで区別する。

## 公理と仮定は別に検査

`Audit.lean` は環境に読み込まれた全 `KM.*` theorem の型と再帰的公理依存を列挙する。
許可する公理は `propext`（命題外延性）、`Classical.choice`（選択）、`Quot.sound`（商の基礎）のみ。
`sorryAx` や独自の未証明axiomがあれば監査を失敗させる。
外部Brouwerも最終存在定理からの再帰的依存として検査され、Brouwer単独の型・公理も表示する。

公理監査の成功は、定理の引数に残る数学的仮定の証明を意味しない。
初期の `finite_construction_with_bne` 等は条件付き中間定理であり、現在も入力を明示している。
最終 `KM.mainTheoremStatement_proved` は `MainTheoremStatement` の正確な定義を証明し、その内部で補正・PDE解・有限実装・全BNE評価を供給した。
最終の仮定は有限I/A_i、各card(A_i)≥2、g∉原稿通りのZだけである。
補正可能性やPDE解の存在を未証明のfieldへ移してはいない。独立した型の読み戻しは `main-proof-declaration-semantic-audit.md`。

## 主結果の判定

| 対象 | 実行検証の状態 |
|---|---|
| 一般人数の `thm:outcome_determinacy` | `KM.mainTheoremStatement_proved`。MainProof build3 exit 0。未証明依存なし、標準3公理のみ。 |
| 一般人数の `thm:main` | `KM.corollaryStatement_proved`。同じbuild3 exit 0。完成した主定理から証明、標準3公理のみ。 |
| プレーヤー集合が空または一元の主定理・系 | `SubsingletonPlayers` でactual E・BNEを構成し依存を閉じて実行成功。 |
| Direct Belief Correction全命題 | 実行成功。原稿との独立照合も実施。追加の未証明補正・幾何仮定なし。 |
| 原稿通りの全利得空間のZ零性 | 実行成功、追加の数学的前提なし。 |
| actual finite elaborationのBNE存在 | 実行成功、有限性・原稿の行動数条件から導出。 |
| コンパクト性、全状態TV、sSupの仕上げ | 実行成功。実装の分子近似・解析・正常性・質量等の入力も最終実構成から供給済み。 |

その他の局所結果の範囲と依存は [dependencies.md](dependencies.md)。

第16回統合検査: `bash scripts/build.sh > logs/build-driver-sixteenth.log 2>&1`、exit 0。`lake build KM` は7584 jobs成功。`#audit_km` は2,844 theorem declarationsについて全推移的公理依存が propext / Classical.choice / Quot.sound のみであることを確認し、全宣言の型も出力した。第16回にはactual PDE→全feedback集中/N選択、arbitrary correlated single actuator、idealScores、finite component merge、subsingleton players、bad二点分布、mass会計を統合。

第16回開始後に追加した `ActualStateDecomposition` はbuild3 exit 0（7374jobs）、`ActualNumeratorCompletion` はbuild1 exit 0（7383jobs）。いずれも主要declの公理は標準三公理のみ。後者は happrox/hprior/hnormal/hadded を実構成から供給する条件付き仕上げであり、一般主定理の無条件証明とは報告しない。

第17回統合検査: `bash scripts/build.sh > logs/build-driver-seventeenth.log 2>&1`、exit 0。ビルド7601jobs、3,031 theorem declarationsについて標準三公理のみ、全型も出力。実装の精度列・actual prior/fulloutcome/正常率・main parameter selection・conditional numerator completion を含む。MainProofはこの回にはまだ含まれていない。入力3ファイルも同時に再hashし、開始時の全hashに一致（`input-sha256-rechecked-17.txt`）。

## 主定理まで接続した最終実行

- `.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.FeedbackRealization > logs/feedback-realization-build2.log 2>&1`：exit 0、7510 jobs。実ゲーム列・全BNE分子近似・実noise質量予算を証明。
- `.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.MainProof > logs/main-proof-build3.log 2>&1`：exit 0、7608 jobs、MainProof 7.6秒。主定理・系を目標の仮定だけから証明。
- `KM.outcome_determinacy`、`KM.mainTheoremStatement_proved`、`KM.corollaryStatement_proved` の `#print axioms` は全て `[propext, Classical.choice, Quot.sound]`。
- 初回MainProofのエラーは有限和に使うFintypeインスタンスの照合、二回目は自動で解けた後の余分なtacticであった。三回目で修正し成功。失敗ログの回復用sorryAxを成功結果と混同しない。
- `KM.lean` に `import KM.MainProof` を追加し、Auditに最終宣言の全文・公理と同じZの零性を追加した。
- 第18回 `bash scripts/build.sh > logs/build-driver-eighteenth.log 2>&1`：**exit 0**。ビルド7612 jobs成功。`AUDIT PASSED: 3138 theorem declarations`、全宣言の型と推移的公理依存を出力し、標準三公理以外がないことを確認した。主定理・系・同じZの零性の最終公理出力まで終了している。

`rg` による `KM/` と使用する `FixedPointTheorems/` の文字列検査では、sorry/admit/sorryAx/独自axiomの実コードは見つからなかった（axiomという語を説明するコメントのみ）。この文字列検査はLeanの推移的公理監査の代替ではない。

独立検査：`.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean checks/MainProofIndependentAudit.lean`、exit 0（`logs/main-proof-independent-audit.log`）。最終3宣言と同じZの零性を再確認し、さらに一つの実E・非空BNE・全BNE対の全outcome sSupを明記した展開形、系の展開形、Z零性の計3定理を適用証明した。これら全7宣言も標準三公理のみ。数学への読み戻しと実行結果は `main-proof-declaration-semantic-audit.md` に分けて記載した。

終了前の入力再検査は `input-sha256-final.txt`。3入力全て初回と一致を実行確認。確定したLeanソース・統合入口・監査・固定環境ファイルのSHA-256は `final-source-sha256.txt`（270ファイル）。

最終統合ログの位置：`axiom-and-assumption-audit.log` 21298行が全3,138宣言の監査成功、22708行が二人以上の主定理、22714行が全有限人数の主定理、22719行が系、22722行が同じZの零性の公理出力。最終定理の仮定を別担当が展開して実行確認した記録と合わせて、ユーザー指定の「実行・定式化の対応・補った議論」の三つを区別して判定した。
