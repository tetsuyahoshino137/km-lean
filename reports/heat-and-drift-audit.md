# Drift・Gaussian 二次モーメント・熱作用素強連続性の独立意味監査

監査日: 2026-09-09。唯一の数学的基準は読み取り専用の
`paper/260908main5.tex`。
対象は `KM/FeedbackDrift.lean`、`KM/GaussianMoments.lean`、
`KM/HeatContinuity.lean` と、それらが実際の定義を使うことを確認するための
`RegularizedResponse`、`HeatKernel`、`HeatC1`、`BoundedC1`。
Lean ソースの変更は行っていない。

**結論:** 以下の局所定理について数学的な不一致は見つからなかった。
drift の定数、Gaussian の分散係数、強連続性の関数空間と量化は正しい。
PDE 解の存在・正則性を仮定へ隠して証明した箇所もない。
ただし、これらの結果は原稿の `lem:parabolic` 全体の証明ではない。

## 原稿 405–423: 実際の正則化応答と結合 drift

`RegularizedResponse.response` は、コンパクトな非空 simplex 上の
`σ·Y − η Σₐ σₐ²` の最大化子を、**証明済みの最大化子存在**から選ぶ。
`η > 0` の下では一意性と平方完成が証明され、
`response_is_projection` は `Y/(2η)` からの二乗距離が全 simplex 点以下という
射影の定義的性質を与える。未定義の応答や任意の Lipschitz 関数への置換ではない。

`FeedbackDrift.lean:13` の `feedbackDrift` は、座標集合
`D = Σ i, A i` の **EuclideanSpace** 上で各 player の応答を結合する。
`feedbackDrift_bound`（34 行）と `feedbackDrift_lipschitz`（58 行）は

\[
\|f_\eta(Y)\|_2\le\sqrt{|I|},\qquad
\|f_\eta(Y)-f_\eta(W)\|_2\le\frac{1}{2\eta}\|Y-W\|_2
\]

を証明する。各 block の二乗ノルムが 1 以下なので第一定数は正しく、
二人の場合は `√2`。第二定数に player 数や action 数の余分な因子はない。
各 block の強単調性型不等式を足し、全座標の Cauchy–Schwarz を使う証明は、
原稿の射影の非拡大性による証明と同じ主張を与える別証明である。
boundedness は任意の実数 `η` に対して成立するが、一意性・Lipschitz 性・
`feedbackDriftBCF` の構成には明示的に `η > 0` が必要で、原稿と一致する。

## 原稿 1570–1583: 実際の Gaussian 測度と二次モーメント

`HeatKernel.gaussianLaw` は、各座標の実際の Mathlib 測度
`gaussianReal 0 (ν²*t)` の有限積を Euclidean 空間へ可測同値で pushforward したもの。
`IsProbabilityMeasure` も証明されている。任意の抽象核に期待するモーメントを
仮定した定義ではない。

`GaussianMoments.gaussianLaw_second_moment`（30 行）は、積測度の座標周辺と
一変量 Gaussian の実際の分散定理、有限和と積分の交換から

\[
\int_{\mathbb R^d}\|z\|_2^2\,d\gamma_{\nu,t}(z)=d\nu^2t
\]

を導く。二乗ノルムの可積分性も先に証明される。`ν,t : ℝ≥0` なので
`ν = 0`、`t = 0` の退化 Gaussian と `d = 0` を含む、原稿より広い範囲で正しい。
`ν²t` は座標分散であり、`νt` や `ν²t/2` との混同はない。
この二次モーメント自体は原稿の明示した補題ではなく、次の強連続性を閉じる補助証明である。

## 原稿 1577・1594: BUC と C¹ の強連続性

`HeatContinuity.heatBCF_tendsto_zero`（72 行）の正確な量化は、
**各固定 `d`、各固定 `ν ≥ 0`、各固定 bounded uniformly continuous `f`** について

\[
\lim_{t\downarrow0}\|P_tf-f\|_\infty=0.
\]

`Tendsto` の時間領域は非負実数の `𝓝 0`、値域は実際の
`BoundedContinuousFunction` の sup-norm 距離である。
近接点では `f` の一様連続性、遠方では `2‖f‖∞` を使って一様な二次式 envelope を作り、
上の証明済み Gaussian モーメントで積分誤差を評価する。
envelope の存在や収束を未証明入力にしていない。
`heatBCF_zero` は実際に `P₀f = f` も証明する。

`BoundedC1` は `(u,Du)` の組で、両成分が bounded uniformly continuous、かつ
全点で `HasFDerivAt u (Du x) x` を満たす閉部分空間である。
第二成分は自由な補助変数ではなく **実際の Fréchet 微分**。
閉性と完備性は証明済みである。継承する距離は積の max norm、
`c1Norm` は原稿の `‖u‖∞ + ‖Du‖∞` として定義され、両ノルムの同値評価もある。
和ノルムを Lean の標準 norm instance として再装備してはいないが、
`heatC1_c1Norm_sub_tendsto_zero`（125 行）が明示的に

\[
\|P_tu-u\|_\infty+\|P_tDu-Du\|_\infty\longrightarrow0
\]

を証明するので、原稿で必要な和ノルムでの零時刻強連続性が実際に得られる。
`HeatC1.convolution_hasFDerivAt` は有界な既存微分を支配関数として微分と積分を交換し、
`D(P_tu)=P_tDu` を証明する。単に第二成分をそう名付けているのではない。

## 証明範囲と残る接続

- 得られた収束は各関数を固定する強連続性。全 unit ball に一様な operator-norm 収束、
  全 `ν` に一様な収束を主張していない。
- 監査対象には Gaussian の合成則 `PₛPₜ = Pₛ₊ₜ` の証明がない。
  したがって零時刻収束だけから、全時刻での semigroup 強連続性まで形式検証済みと
  報告してはいけない。
- `HeatC1` は既存の bounded derivative を保つ。原稿 1581 の、微分を持つと仮定しない
  `φ` に対する `‖DPₜφ‖∞ ≤ C_d/(ν√t) ‖φ‖∞` という Gaussian smoothing 評価を
  証明したものではない。
- 原稿 1558–1567 の PDE 古典解、1572–1575 の実際の mild 方程式、
  1585–1594 の時間関数空間上の不動点構成・一意性、1596–1605 の実際の解への
  Volterra 適用と global continuation、後続の Hölder bootstrap は、これらの三モジュールでは
  閉じていない。強連続性の証明にそれらを引数として循環的に導入した箇所はない。
- drift の空間は `EuclideanSpace ℝ (Σ i, A i)`、Gaussian 側は
  `EuclideanSpace ℝ (Fin d)`。`d = Σᵢ |Aᵢ|` に対応する等長線形同値による移送と、
  actual payoff extension/drift を同じ PDE 問題へ代入する統合は、この監査対象では
  実装されていない。これは接続の未完であり、局所定理の数学的誤りではない。

## 確認したビルド記録

`logs/feedback-drift-build-2.log`、`logs/gaussian-moments-build-3.log`、
`logs/heat-continuity-build.log` は成功終了を記録している。
そこに表示された主要定理の `#print axioms` はすべて
`[propext, Classical.choice, Quot.sound]` のみであり、`sorryAx` や追加公理はない。
この監査は宣言・証明・依存定義の読解と既存ログの照合で、全原稿の完全検証を意味しない。
