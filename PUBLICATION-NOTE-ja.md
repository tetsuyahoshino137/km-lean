# 公開用パッケージについて

このパッケージは、[260908main5.tex](paper/260908main5.tex) の主定理と KM robustness に関する系の Lean 形式化を、再検証できる形に整理したものです。参照原稿・付属のスタイルファイル・参考文献ファイル、および採用した証明ソースは元の内容を保持し、公開向け README と別ファイルの [abstract.tex](paper/abstract.tex) を添えています。現在の論文題名は「Generic Games Have Elaborations with Nearly Unique Equilibrium Outcomes」です。2026-09-09–10の元の梱包・検証作業では GitHub 等への公開は行っていません。今回の説明・ライセンス更新は [GitHub公開用コピーの記録](reports/github-publication.md)に区別して記載します。

参照原稿の SHA-256 は次のとおりです。

```text
602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806
```

最終結果は [KM/MainProof.lean](KM/MainProof.lean) の `KM.outcome_determinacy`、`KM.mainTheoremStatement_proved`、`KM.corollaryStatement_proved` です。任意の有限プレーヤー集合、各プレーヤーの行動数が2以上、原稿と同じ例外集合 Z の外、という仮定を保っています。主定理は任意の ε,ρ > 0 に対して、**同じ一つの有限 ε-elaboration E の全 BNE 対**について、追加状態を含む全行動分布の TV 距離の上限が ρ 未満となることと、E の BNE 非空性を同時に証明します。系は可算タイプの elaboration 全体を量化する KM robustness に対し、robust な純粋プロファイルが高々一つと結論します。均衡の一意性や robust プロファイルの存在を主張するものではありません。

主定理に必要な補正・PDE・有限情報構造・実装・極限の入力は最終証明の内部で供給しています。一方、原稿のすべての補題を最大限の一般性で形式化したものではありません。非compact初期値の一般PDE命題、任意の filtered probability space の比較、一般 realization 命題とその(d)等の追加範囲は、[検証範囲](reports/verified-scope.md)で区別しています。Direct Belief Correction は必要な sign-cell 幾何による別証明を用いて全命題を証明しています。

原作業の最終統合監査は 3,138 個の `KM.*` theorem 宣言について標準3公理のみと記録しています。この数値と過去の成功ログは**元作業の検証記録**です。今回の配布用コピーで何を新たに実行したか、キャッシュ利用の有無、結果と対象数は [公開用コピーの検証記録](reports/publication-validation.md)を参照してください。過去の報告にある「独立監査」は形式化作業内の別担当・別検査を意味し、外部認証ではありません。Lean の実行検証と、原稿を数学的に読み戻して行う意味の照合も区別しています。

再実行環境は Lean 4.24.0、Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` と依存固定ファイルで指定しています。導入と実行方法は [README](README.md)を参照してください。著者の承認により、独自ソフトウェアと付随文書には [MIT ライセンス](LICENSE)、`paper/` 内の著者原稿には別途 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) を適用します。Brouwer 証明の5ファイルについては、harfeの著作権表示を含む既存の [MIT ライセンス](FixedPointTheorems/LICENSE)を保持しています。対象の区別は [LICENSE-STATUS.md](LICENSE-STATUS.md)に記載します。

元の梱包作業中に、原稿の系の証明末尾の参照が `thm:main` から `thm:outcome_determinacy` に更新されていました。元の原稿は梱包作業では編集していません。検証時点の原稿 `paper/260908main5.tex` に加え、この一箇所を修正した梱包時点の参照修正版 [260908main5_current.tex](paper/260908main5_current.tex) を同梱し、[差分](reports/manuscript-reference-update.patch)を記録しています。`_current` というファイル名ですが、現在の論文を指すものではありません。この二つの保存版の間では、定理文や数式の変更はありません。
