# Actual good type に対する連続 belief correction

`KM/GoodTypeCorrection.lean`、namespace `KM.GoodTypeCorrection`。
唯一の数学的基準は読み取り専用 `260908main5.tex`。
対応は 1440–1459 行の Stage 1 と、894–920 行の全相手 joint belief。

`generic_uniform_constants g hg` は、各 `gameMatrix g i` に証明済み
`DirectBeliefCorrectionStatement` を適用し、**ゲーム `g` と有限 `I,A` のみから**
正数 `κ₀,C` を選ぶ。`N`、prior、type、`V`、noise scale、regularization はこの定理に登場しない。
各幾何定数を `C_i` とすると実装の共通上界は `C = 1 + Σ_i C_i`。
原稿の `max_i C_i` と異なる有効な上界を使い、有限個の正半径の共通下界と
`1/(2C)` の最小値で `κ₀` を取る。結果は `Cκ₀ ≤ 1/2`、全 player について
`0 < κ < κ₀`、任意の固定 `λ ≥ 2Cκ` に対応する補正写像の存在。
原稿の canonical choice `λ = 2Cκ` が `0 < λ ≤ 1` を満たすことも
`canonical_mass_bounds` で証明した。

`generic_all_finite_good_type_corrections` は、この定数選択の**後**に任意の
`N > 0`、actual payoff extension `V` とその Lipschitz 定数 `L`、
`ν,η ≥ 0`、`s > 0`、`κ = s + 2η < κ₀`、共通の固定 `λ ≥ 2Cκ` を導入する。
各 actual good type `t` について、実際の全 strategy space 上の写像

\[
r_{i,t}:\Sigma_N\longrightarrow\Delta(A_{-i})
\]

を構成し、以下を証明する。

- 全 joint coordinate の連続性と、全戦略での非負性・総和 1。
- `q_i(t,x)(b)=0 ⇒ r_{i,t}(x)(b)=0`。すなわち元 belief の支持の外へ質量を出さない。
- `(q_i(t,x)+λr_{i,t}(x))/(1+λ)` の確率性。
- 元の own action set 上で
  `bestReplies(G_i ((q_i+λr_i)/(1+λ))) = bestReplies(w_i(t,x))`。
  最大化子集合の等式なので **全 ties を保持**する。
- actual feedback error がゼロなら `r_i(t,x)=q_i(t,x)`。

構成は `goodCorrectionInput` の連続写像と証明済み幾何補正を合成し、
有限行列座標から元の joint opponent profiles へ逆再添字する。
actual `q` の確率性・連続性、`w−Gq` の good-type bound を前提に置かず、
`TimeAgentPayoff` と `BeliefCoordinates` から適用する。
途中の `actual_good_type_correction` は明示的に一つの `CorrectionAt` を入力とする
合成補題だが、最終 generic 定理ではその入力は証明済み幾何定理で解消される。

さらに `generic_fixed_extension_good_type_corrections` は `PayoffExtension` の
存在定理を適用し、**generic な `g` のみから** `κ₀,C,V,L` を全 `N` の前で同時に選ぶ。
`V` が smooth かつ compact support を持つこと、`L > 0`、global Lipschitz 性、
block-simplex 上の actual payoff polynomial との一致も結論に含む。
したがってこの wrapper に payoff extension の存在・一致・Lipschitz 性を仮定として
残してはいない。正則化・noise・許容値の数値条件と good type の選択は、
その後の普遍量化と明示条件である。
PDE 比較、均衡の一意性、Markov 性などは使わない。
actuator、追加型・追加状態、common prior の実装、realization の全 BNE 条件は
この結果の結論ではなく、未完の実装側に残る。

検証記録: `logs/good-type-correction-build.log`、
`scripts/good_type_correction_audit.lean`、`logs/good-type-correction-axioms.log`。
全 6 定理の再帰的公理依存は `[propext, Classical.choice, Quot.sound]` のみ。
