> Distribution note (2026-09-09): the report below describes the original working project. This publication copy includes only the five used Brouwer source files and their MIT license; the unused Kakutani file is not included. See [distribution-notes.md](distribution-notes.md).

# Brouwer と有限評価系の均衡存在

## 取得元と検査

Mathlib の固定版には必要な Brouwer 宣言が見つからなかったため、公開プロジェクト
[harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838)
の commit `770940ddf9878cf61952ed53d910b92bca841838` を取得した。
MIT License（2026 harfe）は `FixedPointTheorems/LICENSE` に保存。
原取得ソースは `vendor/fixed-point-theorems-lean4`。

元プロジェクトの Lean 4.32.0 から、当作業の固定 Lean 4.24.0 / Mathlib へ以下のみ移植した。

- `cubical_sperner_prep.lean`: 自然数の `not_lt_zero` を `Nat.not_lt_zero` と明示。
- `cubical_sperner.lean`: 有限集合上の全射から単射を得る API を旧版の `Finite.injective_iff_surjective.mpr` に合わせた。
- 同ファイル: Finset membership の簡約結果に合わせて既存の同値証明を直接適用。
- `apply_cubical_sperner.lean`: 旧版で実数専用の数列極限定理への明示型引数を除去。

数学的仮定の追加はない。`logs/brouwer-port-build-4.log` は成功。
`brouwer_fixed_point` 自体の型を表示し、有限次元実ノルム空間の空でないコンパクト凸集合の
連続自己写像という通常の仮定だけであることを確認。
再帰的公理依存は `propext`, `Classical.choice`, `Quot.sound` のみ。
公開先の説明を検証済みの根拠にせず、移植した証明をここで実行している。
`kakutani.lean` は参考として同梱されるが主ビルドから未使用・未検査。

## 当論文への接続

`KM/NashMap.lean` では評価ベクトルを固定し、
`gain_a=max(0,w_a-Σ_b x_b w_b)`、
`improve_a=(x_a+gain_a)/(1+Σ_b gain_b)` と定義した。
これは単体の連続自己写像であり、固定点なら正の混合確率を持つ各行動が評価を最大化する。
同順位の場合の任意混合を除外しない。

`KM/FeedbackExistence.lean` の `continuous_evaluation_equilibrium` は、有限個の座標 `c` と
各座標の有限非空行動集合に対して、候補戦略の連続な評価ベクトル `w(x)` を任意に与えると、
全座標で支持が最適反応集合に含まれる候補が存在することを証明する。
`w` が当該座標自身に依存してもよい。`w(x)` の戦略依存性を微分していない。
これは一般の有限 feedback 系の存在定理であり、存在を追加フィールドで仮定していない。

`logs/feedback-existence-build-2.log` は成功、同宣言の再帰的公理も標準の3つのみ。
実際の `Elaboration.IsBNE` への適用は別モジュールで行う。
この存在定理だけでは実装命題・解析評価・主定理の構成は証明されない。
