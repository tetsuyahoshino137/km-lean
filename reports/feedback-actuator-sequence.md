# 固定した有限問題に対する実 actuator の精度列

`KM/FeedbackActuatorSequence.lean` の `exists_actual_sequence` は、実際の `FeedbackActuatorMergedInputs.exists_simultaneous_outputs` を各段階で適用し、一つの列

`P : ℕ → ∀ k : Block S a₀, Parameters (agent S a₀ k).1`

を同時に選ぶ。`Parameters` に入るものは有限 Expr、probe 数、label 数、正の内部 raw mass であり、評価定理・均衡・正則性を未証明のフィールドに格納したものではない。

量化順序は、固定した有限 time-agent 問題 `N,hN,S`、行動、`lam>0`、連続な確率目標 `r,q`、次に列全体 `P`、次に任意の段階 `l`、任意の original payoff table `u`、最後にその一つの実 merged game の任意の BNE である。`r,q` の連続性・確率性はこの構成の明示的な目標条件であり、別モジュールの `FeedbackIdealScores` が実際に供給する。実装評価そのものを条件として要求しない。

精度列は `outputTolerance l = internalTolerance l = 1/((l:ℝ)+1)`。全段階で正であり、両列ともゼロへ収束する。定理の結論は以下である。

- 各段階の実 component の raw mass を正の合成重みで足した内部質量は `internalTolerance l` より小さく、その質量自体もゼロへ収束する。
- 実正規化定数 `Z_l` は正であり、厳密に `1 + weightedInternalMass_l + fixedOutputMass` に等しい。出力質量には good/bad 全ブロックを含む。
- 任意の `u` を割り当てた実ゲームの全プレーヤーの型は有限。元型の埋め込みは単射で、元の全観測 profile の実 prior は `p(t)/Z_l`。全型の周辺は正で、実 BNE が存在する。
- その実ゲームの任意の BNE に対し、全出力ブロックの TV 誤差は `outputTolerance l` 未満。各ブロックが見る元戦略は、同じ BNE からの `mergedOriginalStrategy` である。別々の成分の均衡選択を揃える操作はない。

`fixed_error_tendsto B G` は任意の固定実数 `B,G` に対し、`B*outputTolerance l+G*internalTolerance l → 0` を証明する。固定有限問題から後で選ぶ利得上界 `M` 等はこの固定係数に含められる。利得分子の実際の誤差評価と target の一致は別モジュールの担当であり、このファイルでは仮定して完成を主張しない。

全追加質量がゼロへ収束するとは主張していない。固定した有限問題の出力予算は `Z_l` の式にそのまま残る。収束させるのは内部補助質量と出力近似誤差である。

Lean 4.24.0 で実行終了コード 0。`fixed_error_tendsto` と `exists_actual_sequence` の再帰的公理依存は `propext`, `Classical.choice`, `Quot.sound` のみ。出力は `logs/feedback-actuator-sequence.log` にある。
