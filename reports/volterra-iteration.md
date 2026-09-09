# 弱特異 Volterra 不等式の自己代入

`KM/VolterraIteration.lean`、namespace `KM.Analysis`。
唯一の数学的基準は読み取り専用 `260908main5.tex`、1598–1609 行。
`Volterra.singular_sqrt_convolution` と `Volterra.integral_gronwall` を使い、
二重積分の可積分性・交換・自己代入を実際に証明する。

一般化した最終定理 `singular_volterra_bound_on` の明示入力は以下のみ。

- `0 ≤ T ≤ 1`、`L : ℝ → ℝ` が `[0,T]` 上連続。
- `L₀, κ ≥ 0`、全 `t ∈ [0,T]` で `L(t) ≥ 0`。
- 全 `t ∈ [0,T]` で、実際の Lebesgue 区間積分による

  \[
  L(t)\le L_0+\kappa\int_0^t\frac{L(s)}{\sqrt{t-s}}\,ds.
  \]

結論は原稿と同じ

\[
L(t)\le L_0(1+2\kappa)e^{\pi\kappa^2t}\qquad(0\le t\le T).
\]

`T` より後の不等式や連続性を要求しない。元の `[0,1]` 版
`singular_volterra_bound` はこの定理の wrapper として保持している。

核 `sqrtKernel(u)=(sqrt u)⁻¹` は `u≤0` で 0。
端点でのこの値は積分を変えず、`s≤r` の三角形外を 0 とする長方形での
Fubini 計算を可能にする。実装した主要な段階は以下。

1. 既証明の `∫_r^t k(t−s)k(s−r) ds = π` が非零であることから、
   Mathlib の `intervalIntegrable_of_integral_ne_zero` により kernel pair の
   可積分性を回収する。可積分でない Bochner 積分は定義上 0 なので、この推論は有効。
   積分値や beta convergence を新しい仮定にはしていない。
2. 三角形外での零性と隣接区間の和で、各 `0≤r<t` について同じ積分を `[0,t]` へ延長。
3. `sqrtKernel_double_integrable` は実際の積測度
   `(volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))` 上で
   `k(t−s)k(s−r)L(r)` の絶対可積分性を証明する。積測度の可積分性判定を用い、
   内側のノルム積分は a.e. `π|L(r)|` と計算する。
   `r=t` の例外は singleton の零測度で処理する。
4. `sqrtKernel_double_integral` は実際の `integral_integral_swap` を適用し、

   \[
   \int_0^t k(t-s)\int_0^s k(s-r)L(r)\,dr\,ds
   =\pi\int_0^t L(r)\,dr
   \]

   を導く。`sqrtKernel_double_intervalIntegrable` は自己代入後の外側 integrand の
   可積分性も証明するので、単に積分記号を書いただけではない。
5. `sqrtKernel_self_substitution` は元の不等式に非負の `k(t−s)` を掛けて積分し、
   `∫_0^t k(t−s)ds=2√t≤2` と上の二重積分恒等式を使って
   `L(t) ≤ L₀(1+2κ)+πκ²∫_0^tL` を導く。
6. 証明済み通常の integral Gronwall を適用する。
   最終 wrapper は `L(max 0 (min T t))` という実際の連続拡張を使い、
   `[0,T]` の外側の連続性を要求しない。

`T=0`、`t=0`、`κ=0`、`L₀=0` を含む。自己代入や Fubini、可積分性、通常の積分不等式を
最終定理の仮定へ移してはいない。
一方、`L` が未構成の PDE 解の gradient norm に等しいことや、PDE 解が入力の弱特異
不等式を満たすことは証明していない。この明示的な scalar recurrence の入力と
PDE の存在・正則性は区別する必要がある。

さらに `volterraGradientBound L₀ κ = L₀(1+2κ)exp(πκ²)` は `T` に依存しない。
`singular_volterra_uniform_bound_on` が全 `t≤T` でこの同じ上界を与える。
明示的な追加入力 `U(t) ≤ V₀ + B∫₀ᵗL(s)ds`、`B≥0` がある場合は
`value_gradient_uniform_bound_on` が

\[
U(t)+L(t)\le V_0+(B+1)L_0(1+2\kappa)e^{\pi\kappa^2}
\]

を証明する。従って `U=‖u(t)‖∞`、`L=‖Du(t)‖∞` と接続すれば C¹ 和ノルムの一様上界。
`volterraC1Radius = 1 + V₀ + (B+1)volterraGradientBound` は `V₀≥0` の下で正となり、
`value_gradient_lt_fixed_radius_on` が全時刻でこの固定半径の内部に入ることを証明する。
半径は初期 bound と定数のみから決まり、現在の存在終了時刻 `T` に依存しない。
`U` の評価を PDE から導いたという主張はしていない。

検証: `logs/volterra-iteration-build.log`、
`scripts/volterra_iteration_audit.lean`、`logs/volterra-iteration-axioms.log`。
ビルド・監査とも exit 0。全 26 定理の再帰的公理依存は
`[propext, Classical.choice, Quot.sound]` のみで、`sorryAx`・追加公理なし。
