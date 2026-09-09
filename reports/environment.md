# 固定した実行環境

- Lean 4.24.0、コンパイラ commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`。
- Mathlib v4.24.0、commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。
- 全依存のリビジョンは `lake-manifest.json` に固定。
- 実行ホスト: macOS arm64。Lean とキャッシュはこの新規作業ディレクトリ内に配置。
- 配布アーカイブ SHA-256: `17ee554702c199fc03f37b1c3708245671c93f5d932dcff55a03fa6cdb5e5adf`。
- 初回の入力ハッシュ: `input-sha256.txt`。原稿・補助ファイルへの書込みなし。

公式配布元は [Lean](https://github.com/leanprover/lean4/releases/tag/v4.24.0)、
[Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7)。
公式キャッシュの取得完了は `logs/lake-update.log` に記録。

`bash scripts/build.sh` は全プロジェクトをビルドした後、各定理の推移的公理依存と宣言された型を出力する。
通常の Lean 基礎公理 `propext`, `Classical.choice`, `Quot.sound` 以外が検出されると監査は失敗する。
この検査と別に、条件付き定理の仮定は `axiom-and-assumption-audit.log` と数学報告で点検する。

新しい macOS arm64 環境では最初に `bash scripts/bootstrap-macos-arm64.sh` を実行する。
他の環境では固定版 Lean を用意し、`lake exe cache get`、`bash scripts/build.sh` の順に実行する。
Mathlib キャッシュは配布物の取得であり、このプロジェクト独自の定理の検証を代替しない。

最終段階でMathlib checkoutの `git status --porcelain` は空であることを確認した。固定commitに対するライブラリ本体のローカル変更はない。
