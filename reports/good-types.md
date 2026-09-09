# 戦略に依存しないgood typesと実際の事前分布の確率評価

対象: 読み取り専用原稿 `260908main5.tex` 554–625、926–934行。
実装: `KM/GoodTypes.lean`。`NoisePrior.prior` と `NoiseMoments.terminalWalk` をそのまま用いる。

## 主結果

`KM.GoodTypes.goodSet L ν s` を、原稿通り

`{ t | prefixConditionalMean t (fun ω => L * ν * ‖terminalWalk ω‖) ≤ s }`

として定義した。戦略変数は定義に存在しない。`allGood` は全プレイヤーの型がこの集合に入る事象である。

**無条件に閉じた確率定理:** 有限I,D、N>0、L≥0、ν≥0、s>0のもとで

`allGood_mass_ge : 1 − card I * L * ν * sqrt(card D) / s ≤ (NoisePrior.prior N hN).eventMass (allGood L ν s)`

を証明した。bad mass評価、期待ノルム評価、tower、独立日時の周辺評価を仮定として受け取っていない。既に定義・検証した公平ノイズ経路分布から導出する。この評価にはNが現れず、L=0、ν=0、空のプレイヤー集合・座標集合も許す。

**明示的に条件付きのpayoff定理:** 任意の戦略集合X、有限のプレイヤー別行動集合A_i、任意の誤差関数errorについて、全x・全経路・全行動で

`|error i x ω a| ≤ L * ν * ‖terminalWalk ω‖`

を仮定し、混合行動σの非負性・総和1から正則化項の絶対値≤2ηを実証する。同じgood sets上で全i・全xの実際の関数空間の上限ノルムがs+2η以下になる。`good_sets_probability_and_feedback` はこの条件付きpayoff評価と、無条件に証明済みのactual prior mass評価を同時に述べる。

## 原稿との対応

| 原稿行 | Lean宣言（namespace `KM.GoodTypes`） | 実際に閉じた内容 |
|---|---|---|
| 583–587 | `noiseBound`, `goodSet`, `allGood` | 戦略なしに固定するgood prefix集合。 |
| 589–595 | `expectation_sq_le_second_moment`, `terminalWalk_first_moment` | 確率重みつき有限Cauchy–Schwarzと既証明E‖W_N‖²=dからE‖W_N‖≤√d。 |
| 596–608 | `noiseBound_expectation_le`, `prefixConditionalMean_nonneg`, `prefixConditionalMean_average`, `finite_markov`, `fixed_date_bad_mass_le` | 非負性、tower/testing identity、有限Markov不等式を適用し各日時でbad mass≤Lν√d/s。 |
| 610 | `prior_coordinate_expectation`, `prior_coordinate_eventMass`, `player_bad_mass_le` | actual P_Nの一人の周辺を共通ノイズ経路×一様日時平均へ厳密に変形。全日時でのboundを平均する。 |
| 610–616、926–930 | `finite_union_bound`, `allGood_complement_mass_le`, `finite_complement_mass`, `allGood_mass_ge` | 任意有限n人でbad mass≤nLν√d/s、従ってall-good mass≥1−nLν√d/s。型の独立性は仮定しない。 |
| 564、575–581 | `prefixConditionalMean_abs_le`, `good_type_feedback_bound`, `good_type_simplex_feedback_bound` | 条件付き絶対値評価とsimplex正則化項≤2η。全xの一様性を保持する。 |
| 618–625 | `good_type_simplex_feedback_norm_bound`, `good_sets_probability_and_feedback` | 同一good集合上の∞ノルム≤κ=s+2ηとactual prior確率評価。 |

## 証明上の区別

- **数学的誤り:** この局所対象範囲では見つかっていない。
- **省略された標準証明の補充:** 重みつきCauchy–Schwarz、有限Markov、有限union、補集合の確率を実際の有限和から証明した。日時平均は定義済みpriorの恒等式であり、仮定ではない。
- **別表現:** 条件付き期待値は正prefix事象での有限和の商。Mathlibの測度論的condExpとの橋渡しは本モジュールの主張ではない。完全な共有ノイズ経路に関する期待値を最後まで保ち、積を期待値の外に出していない。
- **未証明入力:** payoff側のpathwise envelopeは明示的な仮定。特定のcutoff extension V、Z^N(x)、実ゲームのw−Gqとの等式やそのLipschitz評価の接続は本モジュールでは構成していない。PDE解・Taylor評価・均衡存在もこの成果ではない。
- **実装障害:** 本局所成果に残るLean検証障害はない。上記未接続事項を完全検証扱いしない。

## 検証

```
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.GoodTypes
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/good_types_audit.lean
```

結果は `logs/good_types_build.log` と `logs/good_types_axioms.log`。
全20 theoremに `#print axioms` を適用する。依存公理は標準の `propext`, `Classical.choice`, `Quot.sound` の部分集合のみ。追加公理・sorryAx・証明穴なし。
