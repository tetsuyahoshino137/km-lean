# 解析・有限ノイズ部分の独立意味監査

2026-09-09。モデル・系担当エージェントが、他担当者の作成した `KM/PayoffExtension.lean`, `KM/GoodTypes.lean`, `KM/BoundedC1.lean`, `KM/ParabolicNonlinearity.lean`, `KM/HeatC1.lean` を読み、通常の数式へ戻して最新版原稿382–403、554–625、897–934、1555–1662行と照合した。必要な定義を解決するため `SmoothCutoff`, `NoisePrior`, `NoiseMoments`, `HeatKernel` も参照した。自分のゲーム定義・ゲート実装の自己監査とは区別する。

## 利得多項式と滑らかな延長

`PayoffCoordinate` は(i,aᵢ)の全組、`PayoffSpace` はその座標を持つEuclidean空間であり、次元はd=Σᵢ|Aᵢ|である。`payoffPolynomial` の(i,aᵢ)座標は

\[
\sum_{c\in A_{-i}}g_i(a_i,c)\prod_{j\ne i}z_{j,c_j}.
\]

相手は一人に縮約されず、すべての相手の行動プロファイルcを列挙する。これは原稿898–901行の式と一致する。各zにおける積は、状態または共通ノイズを固定した後の独立behavioral混合の計算に使う多項式であり、未観測ノイズで条件付けた後の相手の相関を消すものではない。このモジュール自体は条件付き期待値の同値を証明していないため、原稿907–918行の積を期待値内に残す接続と区別する。

`exists_payoff_extension` はこの多項式を固定したコンパクトなcube上で滑らかなbump関数に掛けることから、滑らかなcompact supportを持つVを実際に構成し、単体積上で元の多項式との一致、Euclideanノルムによる全空間のLipschitz性、各階の実際のFréchet微分の全空間有界性と一様連続性を証明する。有界性や微分の一様連続性を未証明の入力へ移していない。上界は各微分階数について存在し、空間点xには依存しない。VとそのLはgおよび有限行動空間から選ばれ、N、ν、実装精度はこの宣言の引数にない。

追加された `exists_payoff_extension_neighborhood` と `exists_smooth_cutoff_neighborhood` も独立に読んだ。単体積を含む**開集合U**を実際に選び、U上でVが元の利得多項式に一致することを結論する。証明はコンパクト集合のノルム上界Rに対して内半径R+1のbumpを使い、Uを半径R+1の開球とする。元のコンパクト集合を開球内に厳密に含める余裕があるため、原稿397行の近傍条件も保持される。既存の単体上の一致定理はこの強い宣言から導かれる。

## strategyと独立のgoodタイプ

`terminalWalk` はEuclideanノルムを持つ正規化された共通Rademacher経路である。`terminalWalk_first_moment` は証明済みの二次モーメントdからCauchy–SchwarzによりE‖W_N‖₂≤√dを得る。

`goodSet L ν s` は、日付kとその観測prefixだけから

\[
\mathbb E[L\nu\|W_N\|_2\mid\text{prefix}]\le s
\]

で定義される。定義にstrategy、評価ベクトル、戦略依存の状態過程は含まれない。条件付き平均は正確率のprefix事象による実際の有限和の比であり、分母の正値性は `NoisePrior` で証明されている。

`allGood_mass_ge` は、実際の共通事前P_Nに対して

\[
P_N\left(\prod_iS_i\right)\ge1-\frac{nL\nu\sqrt d}{s}
\]

を無条件の有限確率計算として証明する。日付ごとのMarkov不等式とtower等式、各プレーヤーの日付の一様平均、最後のunion boundという原稿の順序を保持する。共通経路に起因するタイプ間の相関は消去しておらず、各プレーヤーの周辺事象を評価してからunion boundを用いる。Nに依存しない共通上界であり、N→∞でこの上界が0になるとは仮定していない。一般n人の係数nLν√d/sが原稿930行と一致する。K,Dの構成と一様性はこのモジュールでは扱わない。

`good_sets_probability_and_feedback` のpayoff部分は、全strategy x・全経路・全行動についての `hnoise : |error|≤Lν‖W_N‖₂` と、混合行動の確率条件を**明示した条件付き結果**である。これらから同じgood集合で

\[
\left\|\mathbb E[error\mid\text{prefix}]-2\eta\sigma\right\|_\infty
\le s+2\eta
\]

を得る。係数2ηを保持し、ノルムも実際の有限行動座標の最大ノルムである。ここでη≥0という広い範囲を許すことは、この不等式に関して正しい。原稿が正則化最適反応に要求するη>0を0へ弱めた主張ではない。

`error` とactual V・Z^N・Gqの差との同一視、および原稿560–562行のactual w_i−G_iq_iとの等式は、このモジュールの宣言ではまだ接続されていない。従って質量評価は完証済み、payoff評価はnoise envelopeが明示入力に残る、と分けて報告する。確率の質量評価をこの未接続入力に依存させたわけではない。

## bounded uniformly C1空間

`BoundedC1 E` は、全空間E上のbounded continuous map uと、全空間でbounded continuousな連続線形写像値関数Dの組のうち、u,Dがともに一様連続で、すべてのxに対し `HasFDerivAt u (D x) x` を満たすものからなる。

Dは自由な補助データではなく、実際のFréchet微分であることが定義内で課される。これは原稿1577行の関数空間の定義であり、PDEの存在や正則性を仮定する仕掛けではない。`boundedC1Subspace_closed` は関数と微分の一様極限を取り、微分の一様極限定理により閉部分空間であることを証明する。`boundedC1_complete` はそこから完備性を導く。

Leanがこの部分空間に継承するBanachノルムは

\[
\max(\|u\|_\infty,\|Du\|_\infty)
\]

である。原稿の和ノルムは `c1Norm` として別に定義され、max≤sum≤2maxを証明している。したがって同じ完備位相を表すが、二つのノルムを同じ数として使ってよいわけではない。後続のcontraction定数で必要な係数を保持する必要がある。現在の `HeatC1` の縮小不等式は明示的に原稿の和ノルムを使っている。

## 非線形項の評価

`nonlinearMap f u` は、実際の微分Duを連続線形写像としてベクトルf(u(x))へ適用した

\[
N(u)(x)=Du(x)f(u(x))
\]

である。これはJacobianとdriftベクトルの積であり、成分ごとの積やf(u)を微分した項ではない。`nonlinearMap_bound` は‖N(u)‖∞≤‖Du‖∞‖f‖∞を証明する。driftのLipschitz定数がこの大きさの評価に入らないことは、原稿の線形Volterra評価に必要な点と一致する。

`nonlinearMap_difference_bound` はfの大域Lipschitz定数Lと‖Dw‖∞≤Rから、全xについて

\[
\|N(u)(x)-N(w)(x)\|\le
\|f\|_\infty\|Du-Dw\|_\infty+LR\|u-w\|_\infty
\]

を得る。右辺はxと独立であり、原稿1587–1590行の差の評価に対応する。fの微分可能性は課していない。この独立読解の後、監査担当自身が空間内2点の差の評価と一様連続性の補助定理を追加し、実行した。後述の通り、この新規証明は他者のコードへの独立監査とは区別する。

これらは非線形項の評価であり、mild方程式、時間関数空間の自己写像、局所contractionの時間T、解の延長、Volterra/Gronwallの導出を仮定したり証明したりするものではない。

## 熱作用素のC1保存

`HeatC1` は任意の確率測度μに対して

\[
P_\mu u(x)=\int u(x-z)\,d\mu(z)
\]

を実際のBochner積分で定義する。有界連続性から可積分性を証明し、一様連続性をeps–deltaで保存する。すでにu∈BoundedC1である場合、boundedな実際のDuをdominating functionにして積分下微分を正当化し、

\[
D(P_\mu u)(x)=\int Du(x-z)\,d\mu(z),\qquad
\|P_\mu u\|_{C^1}\le\|u\|_{C^1}
\]

を原稿の和ノルムで証明する。

`heatC1` に渡す `gaussianLaw d ν t` は平均0、各座標の分散ν²tの独立GaussianをEuclidean空間へ移した測度である。νの2乗、時間t、Euclideanノルムを保持している。ν,t≥0を許し、t=0でも上述の保存・縮小命題を定義できることは正しい。ただしP₀=idの等式やtに関する強連続性は、このファイルにまだ宣言されていない。

ここで微分しているのはもともとC1のuである。原稿1581行の、有界なφから新たな微分を作る特異平滑化評価 `‖DP_tφ‖∞≤C_d/(ν√t)‖φ‖∞` を証明したものではない。Gaussian kernelの微分、Hölder評価、時間正則性、全区間PDE存在と一意性も未完である。この保存結果を `lem:parabolic` の完証や有限ゲームの均衡一意性と読み替えてはならない。

## 監査結果と検証範囲

今回読んだ定義・宣言について、難しいPDE存在命題を型クラスや構造体のfieldへ移した箇所、相手の積を期待値外に出した箇所、ν²や2ηの取り違え、全空間評価をコンパクト領域内だけにした箇所は確認されなかった。上記の公開結論の範囲と未接続部分は残る。これらは一般主定理の未証明依存を閉じたことを意味しない。

5モジュールの独立buildを実行し成功（exit 0）。記録は `logs/analysis-semantic-audit-build.log`。主な宣言の引数と再帰的公理依存を `logs/analysis-semantic-declarations.lean` の別途実行でも点検し成功（exit 0）。いずれも `[propext, Classical.choice, Quot.sound]` のみであり、宣言の明示入力は上記の通り監査した。記録は `logs/analysis-semantic-declarations.log`。読解によるTeXとLeanの意味照合は、人間向け数学へ戻した監査であり、TeX構文との意味同値そのものをLeanで証明したものではない。


## 独立監査後に追加した補助証明

監査担当自身が `ParabolicNonlinearity.lean` に次を追加した。これらの新しい証明については自己点検であり、上記の他者の定義を逆翻訳した監査とは区別する。

`nonlinearMap_spatial_difference_bound` は全x,yについて

\[
\|N(u)(x)-N(u)(y)\|\le
\|f\|_\infty\|Du(x)-Du(y)\|
+L_f\|Du\|_\infty\|u(x)-u(y)\|
\]

を実際の非線形写像について証明する。`nonlinearMap_uniformContinuous` はこの評価とu,Duの一様連続性を用い、R=1+‖f‖∞+L_f‖Du‖∞を固定して、両関数のε/(2R)に対応する共通の入力幅を選ぶことで、N(u)の全空間での一様連続性を証明する。fの導関数やPDE正則性は仮定していない。

`lake build KM.ParabolicNonlinearity` を実際に実行して成功（exit 0）。2つの新規定理の再帰的公理依存も `[propext, Classical.choice, Quot.sound]` のみ。記録: `logs/nonlinearity-uc-build.log`。この追加はHölder評価や特異平滑化そのものを証明するものではない。
