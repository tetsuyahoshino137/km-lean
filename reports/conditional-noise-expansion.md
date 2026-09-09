# 有限ノイズ木の実際の条件付き一次・二次モーメント

`KM/ConditionalNoiseExpansion.lean`、namespace `KM.NoiseMoments`。
数学的基準は読み取り専用 `260908main5.tex`。
345–353 行の fair-bit ノイズと、1673–1679 行の一段整合性計算に対応する。
712–732 行の比較補題は任意の filtered probability space を量化するが、
本ファイルは主定理に必要な固定有限 fair-bit tree に限定する。

`prefixLaw t` は既存の実際の有限 `pathPrior N` を
`prefixEvent t = {ω | observe ω t.date = t}` に制限して正規化した
`DiscreteProb` である。分母の正性は既証明 `prefixEvent_positive t` を使い、
ノイズ分布や条件付きモーメントを新しい仮定にしていない。
`prefixLaw_mean_real` はこのベクトル期待値 API の実数版が既存の
`prefixConditionalMean` と等しいことを証明する。

有限座標型 `D`、任意の prefix `t` に対し、

\[
\zeta(\omega)=\nu\sqrt h\,\xi_{t.date+1}(\omega),\qquad
\Delta(\omega)=hb+\zeta(\omega)
\]

を `EuclideanSpace ℝ D` の実際のベクトルとして定義した。
任意の実ノルム空間 `F`、連続線形写像 `A` と連続双線形写像 `M` について、

\[
\begin{aligned}
E_t[\zeta]&=0,\\
E_t[A\Delta]&=hAb,\\
E_t[M(\zeta,\zeta)]&=\nu^2h\sum_{j\in D}M(e_j,e_j),\\
E_t[M(\Delta,\Delta)]&=h^2M(b,b)+\nu^2h\sum_{j\in D}M(e_j,e_j).
\end{aligned}
\]

二次式には `h≥0` のみが必要で、`ν` の符号や `h>0` は必要ない。
双線形写像の対称性も要求しない。空の座標型、すなわち次元 0 を含む。
実装はベクトルを `Σ_j x_j e_j` と展開し、実際の有限和の期待値を交換した後、
既証明の各座標の条件付き共分散を使う。交差項は線形写像との交換と
条件付き平均 0 から消える。独立性を追加仮定にして消しているわけではない。

`noiseVector_one_eq`、`noiseVector_eq_smul`、`noiseVector_one_norm` は
実際の fair-bit innovation とこの定義の一致、および

\[
\|\xi_{k+1}(\omega)\|=\sqrt{|D|}
\]

を全経路で証明する。従って Taylor 剰余評価に使うノイズ bound は確定した
`sqrt(card D)` であり、確率的な高確率事象への制限ではない。

`prefixLaw_freeze_history` は任意の関数 `f(s,ω)` に対して

\[
E_t[f(\operatorname{observe}(\omega,t.date),\omega)]
=E_t[f(t,\omega)]
\]

を実際の条件付き分布から導く。
`adapted_displacement_linear_mean` と `adapted_displacement_bilinear_mean`
では `b`、`A`、`M` を prefix 全体の任意の関数として量化している。
全過去ビットへの依存が許され、現在の状態だけの関数という Markov 条件はない。
展開点 `x` が全履歴の関数の場合も `A(t)=Dv(x(t))`、`M(t)=D²v(x(t))`
と代入できる。ここで微分の存在や正則性を自動的に主張するものではない。

有限座標 `D=Fin d` の `displacement_bilinear_mean_trace` は
`KM.Analysis.traceBilinear d M` をそのまま使う。親モジュール
`LaplacianTrace.traceBilinear_fderiv_eq_laplacian` により、
`M=fderiv ℝ (fderiv ℝ v) x` を入れた対角和は Mathlib の実際の
`InnerProductSpace.laplacian v x` と等しい。
`displacement_linear_mean_fin` は同じ標準有限座標型における一次版。

Lean 実装上、一般の座標型を `Fin d` に特殊化すると有限経路の列挙や
`DecidableEq` の実装が異なり、直接の定義的変換が重くなる。
`mean_eq_tsum` と `displacement_*_tsum` を通し、有限和の列挙非依存性と
同じ座標単位ベクトルへの合同性を証明して解決した。これは実装上の輸送であり、
数学的仮定・分布・結論を変更していない。

未主張の範囲: PDE 解の存在や正則性、一段 Taylor 剰余の評価、任意の
filtered probability space における比較補題全体、後向き・前向き比較の接続。
これらを本定理の隠れた入力として「完全証明」とすることはしていない。

検証ファイルは `logs/conditional-noise-expansion-build.log`、
`scripts/conditional_noise_expansion_audit.lean` と
`logs/conditional-noise-expansion-axioms.log`。
ビルド・全 18 定理の監査とも exit 0。再帰的公理依存は
`propext`、`Classical.choice`、`Quot.sound` のみで、追加公理・`sorryAx` なし。
