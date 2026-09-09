# Heat smoothing の独立数学監査

監査日: 2026-09-09。唯一の数学的基準は読み取り専用
`paper/260908main5.tex`、1577–1584 行。
`KM/GaussianDensity.lean` と `KM/HeatSmoothing.lean` の実際の定義・主要証明を確認した。
監査対象ソースの変更は行っていない。

**判定:** actual Gaussian law の smoothing へ正しく接続されている。
微分の符号、Euclidean operator norm、`ν√t` の係数、全近傍での積分可能な支配、
導関数の一様連続性に数学的な不一致は見つからなかった。
一方、入力 `φ` の範囲は下記のとおり明確に区別する必要がある。

## actual Gaussian law と基準測度

`coordinateVolume d` は座標 Lebesgue 積測度を `toLp` で
`EuclideanSpace ℝ (Fin d)` へ移送した実際の測度。
`gaussianDensity d v z` は Mathlib の各一変量 `gaussianPDFReal 0 v (z_i)` の積で、

\[
p_v(z)=(2\pi v)^{-d/2}\exp(-\|z\|_2^2/(2v))
\]

に一致する。`gaussianLaw_withDensity` は `v=ν²t>0` の下で、既存の actual
`gaussianLaw d ν t` がこの density を持つことを **測度の等式**で証明する。
積分値と可積分性の両方を density-weighted integration へ移す定理もある。
任意の抽象核や期待される密度への置換ではない。

`coordinateVolume_addHaar` は Lebesgue 積測度の Haar 性を実際の連続線形同値で
移送し、平行移動不変性を導く。`coordinateVolume_negInvariant` も証明済み。
従って `y=x−z` の変数変換は正当化され、

\[
P_t\phi(x)=\int p_{\nu^2t}(z)\phi(x-z)\,dz
          =\int p_{\nu^2t}(x-y)\phi(y)\,dy
\]

が actual operator の等式として得られる。
canonical Euclidean `volume` と `coordinateVolume` の別の同一視を仮定してはいない。
正規化と変数変換は上の actual law 等式・Haar 性で閉じており、その同一視を
追加入力にする必要はない。

## 微分とノルムの定数

`gaussianDensityDerivative` は線形汎関数

\[
Dp_v(z)[h]=-\frac{p_v(z)}{v}\langle z,h\rangle,
\qquad \|Dp_v(z)\|_{op}=p_v(z)\frac{\|z\|_2}{v}
\]

であり、`HasFDerivAt` と `fderiv` への等式が証明される。
指数の `2v` と二乗ノルムの微分の 2 が相殺し、符号も負で正しい。
`p_v(x−y)` の `x` 微分は `Dp_v(x−y)` なので、畳み込みの微分式に
更に負号を付ける必要はない。

actual second moment から `E‖Z‖≤√(dv)` を導き、

\[
\int\|Dp_v(z)\|_{op}\,dz
 =\frac{E\|Z\|_2}{v}\le\frac{\sqrt d}{\sqrt v}
 =\frac{\sqrt d}{\nu\sqrt t}
\]

を証明する。scalar density の勾配ノルムと vector-valued convolution の
rank-one 線形写像の operator norm は区別され、後者では正確に
`‖Dp_v(z).smulRight(φ(x−z))‖ = ‖Dp_v(z)‖op ‖φ(x−z)‖` を使う。
余分な `d` 因子や `1/2`、分散と標準偏差の取り違えはない。

`d=0` も型と証明に含まれる。空積の density は 1、空座標 Euclidean 空間の
線形微分は 0、`√d` の bound も 0 となる。
導関数 UC の証明は `C+1` を使うため `C=0` で破綻しない。
positive-time smoothing は `ν>0,t>0` を明示的に要求する。
`v=0` の点質量を Lebesgue density として扱う誤りは、density-law bridge の
`v>0` 条件によって排除されている。

## 積分下微分の全近傍支配

固定 variance `v>0` について、`‖u−w‖≤1` なら

\[
\|Dp_v(w)\|_{op}\le
C_{d,v}\,p_{2v}(u)(\|u\|_2+1)
\]

という bound を `gaussianDensityDerivative_shift_bound` が証明する。
`‖u‖²≤2‖w‖²+2` による Gaussian exponent の評価から導く実際の不等式である。
右辺の可積分性は doubled-variance Gaussian の総質量 1 と有限 first moment から
`gaussianShiftEnvelope_integrable` で証明される。

`densityConvolution_hasFDerivAt` は各 `x₀` に対し、**同じ**
`C_{d,v} p_{2v}(x₀−y)(‖x₀−y‖+1)‖φ‖∞` が全 `‖x−x₀‖<1` と全 `y` に
通用することを示して Mathlib の積分下 Fréchet 微分定理を適用する。
基準点でだけ支配を証明して済ませていない。
被積分関数・導関数の可測性、基準点での可積分性、支配関数の可積分性、
近傍での各 integrand の実際の微分も全て証明内で与える。
domination、微分交換、smoothing 結論を未証明フィールドとして受け取らない。

## φ の正則性と最終結論の範囲

- `probabilityConvolution_hasFDerivAt` は `φ : Space d →ᵇ Space d`、すなわち
  **有界連続**な vector-valued 関数に適用する。`φ` の微分は仮定しない。
- `smoothedDerivative_uniformContinuous`、`positiveTimeHeatC1` および BCF 版の最終評価は、
  さらに `UniformContinuous φ` を明示的に仮定する。
  固定 kernel 表現とその L¹ operator-norm bound に入力の一様連続性を組み合わせ、
  導関数の一様連続性を証明する。これは空間変数についての主張である。
- 従って原稿の利用範囲である BUC 入力に対して、実際に
  `P_t φ ∈ BoundedC1` と

  \[
  \|P_t\phi\|_\infty\le\|\phi\|_\infty,\quad
  \|D P_t\phi\|_\infty\le\frac{\sqrt d}{\nu\sqrt t}\|\phi\|_\infty,\quad
  \|P_t\phi\|_{\mathcal C^1}\le
  \left(1+\frac{\sqrt d}{\nu\sqrt t}\right)\|\phi\|_\infty
  \]

  が得られる。`BoundedC1` の第二成分が actual Fréchet 微分であることも含む。
- 任意の有界**可測**入力の smoothing 全般、時間変数についての共同連続性、
  kernel の二階微分 bound、PDE の local fixed point・global continuation は、
  この二ファイルの定理の結論ではない。原稿 1581 の記号 `φ` に明示されていない
  最広義の measurable-input 解釈まで形式化済みとは報告しない。

検証記録は `logs/gaussian-density-build.log`、`logs/heat-smoothing-build.log` の成功終了と、
独立の `scripts/heat_smoothing_independent_audit.lean` /
`logs/heat-smoothing-independent-audit.log`。
独立監査は exit 0、確認した全 19 宣言の再帰的公理依存は
`[propext, Classical.choice, Quot.sound]` のみで、`sorryAx`・追加公理なし。
