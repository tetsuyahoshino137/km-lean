# 実際の全フィードバック均衡の条件付き比較定理

更新: この文書の局所定理は型に解析条件を明示した条件付き定理である。
現在は `KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration` が、
固定した smooth compact cutoff と正の ν・η について、実際の大域 classical 解を構成し、
その解析入力を全て供給している。新しい接続と適用範囲は
`reports/parabolic-transport.md` を参照。有限実装・BNE limit の入力は依然として別工程。


`KM/FeedbackComparison.lean`、namespace `KM.ConditionalComparison`。
基準は読み取り専用 `260908main5.tex` の 1670–1724 行。
`actual_feedback_full_comparison` は実際の有限情報構造・戦略・状態を使って、
後退・前進・制御の三つの評価を一つの定理に接続する。
PDE 解の存在・正則性を構成したという意味ではなく、その入力は以下に明示する。

## 最終定理の数学的な逆翻訳

有限 `I`、各 `A_i` が有限かつ非空、`D=Σ_i A_i`、`d=|D|`、`B=√|I|` とする。
任意の `N>0` に対して `h=1/N`、`η>0`、`ν≥0`、`L_f=1/(2η)`、`C₀=LL_f`。
`hC₀≤1/2` を要求する。
`v,v_t : [0,1]×ℝ^D→ℝ^D` は次の全ての明示的条件を満たすものとする。

1. `v(1,z)=V(z)`。各 `t∈[0,1]` で `v(t,·)` は C²。
2. 全時間・全空間で `‖Dv(t,z)‖≤L`、`‖D²v(t,z)‖≤H_M`。
3. `D²v(t,·)` は共通定数 `H_s` で空間 `β`-Hölder。
4. 全 `z` について `v(·,z)` の実際の区間内微分が `v_t(·,z)`。
   Lean では `[0,1]` に関する `HasDerivWithinAt` で、端点も含む。
5. `v_t,Dv,D²v` はそれぞれ定数 `H_t,H_d,H_m` によって、全空間で一様に
   時間 `β/2`-Hölder。全ての定数は非負、`0≤β≤1`。
6. 実際の Fréchet 微分と Mathlib の Laplacian について

   \[
   v_t+Dv\,f(v)+\frac{\nu^2}{2}\Delta v=0,
   \qquad f=\operatorname{feedbackDrift}_\eta.
   \]

これらを満たす `v` は本ファイルでは未構成であり、仮定は最終定理の型に全て
列挙されている。仮の PDE 演算子、仮の正則性フィールドへ置換していない。

実際の有限 feedback problem の**任意の**均衡 `x` について、
`TimeAgentDynamics` の実際の `X_k,Y_k,s_k` を用いる。
canonical process は同じ全 noise path 上で実際に再帰定義した

\[
\widehat X_0=0,\qquad
\widehat X_{k+1}=\widehat X_k+h f(v(t_k,\widehat X_k))
+\nu\sqrt h\,\xi_{k+1}
\]

である。次の定数を取る。

\[
\begin{aligned}
C&=H_t+H_dB+\frac{\nu^2dH_m}{2}
+\frac{H_MB^2}{2}+H_s(B+\nu\sqrt d)^{2+\beta},\\
K_N&=e^{2C_0}C h^{\beta/2}.
\end{aligned}
\]

全 noise path、全 `0≤k≤N` で

\[
\|Y_k-v(t_k,X_k)\|\le K_N,\qquad
\|X_k-\widehat X_k\|\le e^{C_0}L_fK_N,
\]

全 noise path、全 `0≤k<N` で

\[
\|s_k-f(v(t_k,\widehat X_k))\|
\le (1+C_0e^{C_0})L_fK_N
\]

を証明する。したがって原稿の状態・制御の最大値の和にも、これらの定数を加えた
同じ次数の上界が従う。コードでは独立した全時刻評価をそれぞれ与えている。
`C` は `N`、均衡の選択、prefix、経路、位置に依存しない。
`K_N` の `N` 依存は表示した `h^{β/2}` のみ。

## 実証した接続と範囲

`uniform_one_step_on_grid` は global な解析入力から、`IndexedOneStep` の
実際の条件付き期待値 Taylor 評価を `t_k=k/N` で適用する。
時間微分を小区間へ制限することと、小区間全体が `[0,1]` 内にあることも証明する。
`actual_feedback_backward_comparison` はこの評価へ PDE を実際に代入して
`Dv(s_k-f(v(t_k,X_k)))` を得る。

actual feedback equilibrium の応答等式から `s_k=f(Y_k)` を使うので、実均衡版は
原稿の `ρ=0` の必要形である。また `‖s_k‖≤B=√|I|` が実証済みのため、
一般的な approximate-response 版の `B+1` より小さいこの定数を使える。
各候補戦略は全過去 prefix に依存してよく、Markov 制限はない。
均衡を一つ選ぶ手順や一意性の仮定もない。

終端の `Y_N=V(X_N)`、実 conditional tower、noise covariance、一段整合性、
条件付き期待値の収縮、sup norm 再帰、離散 Gronwall は最終定理の入力ではない。
いずれも既証明結果から接続した。
`actual_feedback_forward_from_backward` では `Dv` の実際の一様上界と C² から
平均値定理で `v(t,·)` の Lipschitz 評価を導き、同一 noise の経路ごとの相殺を使う。

`actual_feedback_backward_from_local` は一段整合性を明示的入力として持つ
中間定理である。その入力を追加せずに閉じたものが
`actual_feedback_backward_comparison` と `actual_feedback_full_comparison`。
`actual_feedback_forward_from_backward` の後退評価入力も最終結合定理で供給済み。

原稿 712–732 行は任意の filtered probability space と approximate-response `ρ`
を許す一般補題である。本成果は実際の有限 fair-bit tree と全 actual feedback equilibrium
に必要な `ρ=0` の条件付き比較。一般 filtered-space 補題全体を完成と報告しない。
`ConditionalComparison` の局所・数値接続は `ρ≥0` を含むが、それだけで一般
確率空間の過程が構成されたということにはならない。

実装上は有限列を `min k N` により自然数全体へ延長して数値 API に接続する。
`k≤N` では元の状態との等式を証明しており、終端以降の値を数学的入力にはしない。
原稿の数学的誤りを回避するための変更はない。以上は原稿の有限必要形を
実際の情報構造に接続したもので、主定理全体や PDE 存在の完成ではない。

検証: `logs/feedback-comparison-build.log`、
`scripts/feedback_comparison_audit.lean`、`logs/feedback-comparison-axioms.log`。
ビルドと全 13 定理の再帰的公理監査はともに exit 0。
`actual_feedback_full_comparison` を含む公理依存は標準の
`propext`、`Classical.choice`、`Quot.sound` の範囲内で、追加公理・`sorryAx` なし。
