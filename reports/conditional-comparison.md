# 条件付き誤差から全履歴での数値比較へ

`KM/ConditionalComparison.lean`、namespace `KM.ConditionalComparison`。
読み取り専用の唯一の基準 `260908main5.tex` の 1681–1724 行に対応する。

`conditional_error_bound` は実際の有限確率 `p` について、
`Y=mean_p(Y_next)` と一段の比較関数の剰余評価から、三角不等式・線形写像の
作用素ノルム・応答の Lipschitz 評価だけで

\[
\|Y-Q\|\le\|E_p(Y_{next}-Q_{next})\|
+hL\bigl(\rho+L_f\|Y-Q\|\bigr)+R
\]

を証明する。ここでは一段整合性と応答誤差は明示入力であり、PDE 存在の証明ではない。

`errorSup Y Q k` は `‖fun ω => Y k ω-Q k ω‖`、すなわち Mathlib の有限関数の
実際の sup norm。独立に与えた数値列ではない。
`prefix_errorSup_recurrence` は実際の `prefixLaw (observe ω k)` と
証明済み `DiscreteProb.norm_mean_le` から

\[
(1-hLL_f)a_k\le a_{k+1}+hL\rho+R
\]

を導く。sup norm の再帰や条件付き期待値の収縮を入力にしていない。
`prefix_backward_comparison` は `h=1/N`、`N>0`、`hLL_f≤1/2`、終端誤差 0 と
一段剰余 `R=C h^{1+γ}` から、証明済み `backward_noise_bound` を適用し、
全 `k≤N` で `a_k≤exp(2LL_f)(Lρ+C h^γ)` を導く。

1681–1687 行との実過程の接続には以下を証明した。

- `actual_backwardState_succ_mean`: `TimeAgentDynamics.backwardState` の既存の
  座標ごとの tower identity は、実際のベクトル `prefixLaw.mean` の一段 tower に等しい。
- `actual_forwardState_succ_on_prefix`: 固定 prefix 上で actual `forwardState` と
  actual behavioral `control` は一定であり、次の実 fair-bit innovation のみが残る。
- `actual_forwardState_succ_mean`: その等式を条件付け事象上で用いて、任意の評価関数の
  実際の次状態期待値を、固定位置・固定 drift の一段期待値に書き換える。

1708–1724 行には次の経路ごとの結果が対応する。

- `common_noise_difference_bound`: 同じ noise を持つ二つのベクトル再帰を引き算し、
  noise が期待値を取る前に完全に相殺する。
- `control_difference_bound`: 後退誤差 `K` と二つの Lipschitz bound から
  制御誤差 `≤ρ+L_fK+L_fL_v‖X-X̂‖` を導く。
- `forward_comparison_all_paths`: 任意の経路型と実ベクトル再帰から数値再帰を導き、
  全経路・全時刻で状態誤差 `≤exp(L_fL_v)(ρ+L_fK)`、
  制御誤差 `≤(1+L_fL_v exp(L_fL_v))(ρ+L_fK)` を証明する。

候補制御は現在の Markov 状態の関数である必要がない。過去全体に依存する実際の
フィードバック戦略との接続は上の prefix 恒等式を使う。

本ファイルの一般的な中間定理に残る一段整合性や tower の入力は、
`KM/FeedbackComparison.lean` の実均衡版で既証明の有限確率・解析結果から供給する。
一般の filtered probability space の比較補題全体をここで証明したとは主張しない。

検証: `logs/conditional-comparison-build.log`、
`scripts/conditional_comparison_audit.lean`、`logs/conditional-comparison-axioms.log`。
ビルド・全 10 定理の再帰的公理監査はともに exit 0。
公理依存は `propext`、`Classical.choice`、`Quot.sound` のみ。
