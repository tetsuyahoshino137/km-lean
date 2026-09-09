# 解析部分の実行済み範囲

対象は原稿382–400、903–909、1555–1662行。**主定理で用いるsmooth compact初期値について、全時間PDE・必要な一意性・全空間微分とHölder評価・全feedback集中まで検証済み**。原稿の非compact初期値全体の一般補題は未検証として区別する。
最終宣言は `ParabolicClassicalExistence.exists_global_classical_mildSolution` と `ParabolicActualFeedback.smooth_payoff_feedback_concentration`。独立照合は `parabolic-concentration-semantic-audit.md`、実行記録は `verification.md` と `parabolic-classical.md`。以下はその構成の各段階である。
PDE解の存在や平滑化評価を未証明のfieldに格納したものではない。

## 利得写像と滑らかな拡張

`KM/PayoffExtension.lean`の`payoffPolynomial`は、座標を`Σ i, A_i`とし、
各i,aについて全相手profileを足し上げる多重線形写像Gそのものである。
各profileの係数はg_i(a,a_-i)、単項式は相手各座標の積である。
相手間の相関は、この積を共通ノイズ経路の期待値の内部に残すことによって扱う。
ここで一般の相関分布を独立分布と同一視してはいない。

`exists_payoff_extension_neighborhood`は、混合戦略単体を含む開集合Uと、
U上でGと正確に一致する滑らかなcompact-support写像Vを構成する。
正のglobal Lipschitz定数と、すべての階のFréchet微分の全空間有界性・一様連続性も導く。
Vの構成にN、ν、実装精度は現れない。一般compact集合用の構成は`SmoothCutoff.lean`。

## 完備空間と非線形項

`FeedbackDrift.lean`は各プレーヤーの正則化応答をΣ i,A_iのEuclidean空間で結合した
実際のfを構成する。各blockのsimplex性から||f(Y)||≤√|I|を導き、
blockごとの強単調性評価を足し上げてglobal Lipschitz定数1/(2η)を証明する。
PDEに必要なbounded Lipschitz driftの存在を外部仮定としていない。

`BoundedC1.lean`は、bounded continuousな(u,Du)の組のうち、uとDuが一様連続で、
Duが各点でuの**実際のFréchet微分**であるものを定義する。
この集合が閉部分空間であることを微分の一様収束定理から証明し、完備性を得た。
微分らしい自由なデータを仮定した空間ではない。

継承される距離は組のmaxノルムによる。原稿のsumノルムは`c1Norm`であり、
max ≤ sum ≤ 2maxを証明している。後続の縮小写像構成では、この区別を保つ必要がある。

`ParabolicNonlinearity.lean`は実際にN(u)(x)=Du(x)[f(u(x))]を構成し、
そのbounded-continuous性、sup評価、および原稿の

    ||N(u)-N(w)|| ≤ B||Du-Dw|| + L_f R||u-w||

の各点での一様評価を証明する。fの微分は使用していない。
N(u)の空間一様連続性も、uとDuの一様連続性およびfのLipschitz評価から実証した。
その後の追加宣言と独立監査との区別は`analysis-semantic-audit.md`を参照。

## Gaussian畳み込み

`HeatKernel.lean`は独立座標の分散ν²tのGaussian積測度をEuclidean空間へ移し、
実際の確率測度とheat積分を定義する。積分可能性、sup縮小性、Lipschitz保存を証明した。

`HeatC1.lean`は、既にC1である関数について、積分記号下の実際の微分を正当化し、
Gaussian畳み込みが上記完備空間を保ち、`c1Norm`を増やさないことを証明する。
このファイル単体は任意のbounded関数をC1へ平滑化する特異評価を扱わない。
その後の`HeatSmoothing.lean`で以下の正時間平滑化を別途証明した。

`GaussianMoments.lean`は上記Gaussian法則の実際の二次モーメント∫||z||²=dν²tを証明する。
`HeatContinuity.lean`は、任意Banach値のbounded uniformly continuous関数に対して
P_t f→fを**実際のsupノルム**で証明する。空間全体での二次envelopeと上記モーメントを使う。
さらにP_0=id、actual bounded C1空間の継承maxノルム、および原稿のsumノルムでの強連続性を導く。
ν≥0を先に固定し、t:ℝ≥0が0へ近づく量化である。

`HeatSemigroup.lean`は、実Gaussianの積と畳み込みの変換からP_s P_t=P_(s+t)を証明した。
`HeatTime.lean`では縮小性と時刻0の連続性を合わせ、全時刻t≥0で各C1軌道が
時間方向に一様連続であることを導いた。

`GaussianDerivative.lean`と`GaussianDensity.lean`は、実際の積密度とGaussian法則を同定し、
全有限次元でDp_v(z)=−p_v(z)⟨z,·⟩/v、そのoperator norm=p_v(z)||z||/v、
実際のL1上界√d/√vを証明した。参照測度は座標Lebesgue積のtoLpによるpushforward。

`HeatSmoothing.lean`では、この参照測度の平行移動不変性を証明し、実際の熱積分を
∫p_v(x-y)φ(y)dyへ書き換えた。近傍全体での密度微分を、分散2vのGaussianと
一次多項式の積で支配し、その可積分性も実証したうえで積分記号下の微分を適用した。
これにより任意のbounded uniformly continuous φについて、ν,t>0なら
P_tφは実際のBoundedC1に属し、導関数は空間全体で一様連続、
||DP_tφ||∞≤√d/(ν√t)||φ||∞を証明した。d=0を排除せず、φの微分を仮定していない。

`ParabolicData.lean`は滑らかなcompact-support初期値を実際のC1空間へ束ねる。
プレーヤー・行動添字Σi,A_iからFin dへの線形等長同型を作り、実際の利得拡張Vの
smoothness、支持、元Gとの一致、global Lipschitz性、全階微分の有界・UCをこの座標へ運ぶ。
単なる添字変更でEuclidean評価の定数を増やさない。

`SingularKernel.lean`は、時間の弱特異核の**実際の区間積分**を計算する。
特に∫₀ᵗ(t-s)^(-1/2)ds=2√t、勾配のHölder評価の指数、
HessianのHölder評価の指数を保持する。高階・Hölder評価との接続も `HeatHolderSmoothing` 等および古典解の最終宣言まで完了した。
`Volterra.lean`は実際の二重特異核の内積分=πと、ContinuousOn区間版の積分Gronwallを証明した。
`VolterraIteration.lean`で、二重積分の絶対可積分性・Fubini・自己代入も閉じ、
任意0≤T≤1の[0,T]上だけの情報から原稿のL₀(1+2κ)exp(πκ²t)を導いた。
||u||≤V₀+B∫Lと合わせた固定C1半径も初期データから明示構成した。
実際のmild解がこのVolterra不等式を満たすことは `MildGradientBounds` から全時間延長へ接続済み。

## 主定理用解析の閉鎖と範囲

Gaussianのj=1,2,3微分・消失積分とHölder平滑化、C1 mild積分、局所縮小写像、一様な時間幅による全時間延長、Hessian/時間微分の全空間・全時間Hölder評価、端点のclassical equationは閉鎖済み。実際の有限fair-bit情報構造における任意履歴依存適合的制御の一段Taylor比較から、同じPDE解を用いた全feedback分布集中、任意ρに対するN選択まで証明した。`hfeedback` に未証明解析仮定は残っていない。PDEの一意性を有限BNEの一意性と読み替えていない。

未形式化の一般性は、原稿の非compact smooth bounded-derivatives初期値の全classical正則性、任意jの一般heat式、一般filtered probability space/一般noise/誤差付き応答の比較命題全体である。主定理で実際に必要な特殊形を明示している。

## 実際の局所mild解（追加）

`C1Evolution` と `HeatSmoothingEvolution` は、実C1空間上の非線形写像の局所Lipschitz性と、正時間の熱作用素の時間・入力の共同連続性を証明した。`MildOperator` は特異な時間積分をC1空間で実際に構成し、その連続性とvalue成分の原稿積分式への一致を証明する。`MildFixedPoint.exists_local_mildSolution` は実作用素の自己写像性・縮小性から局所解、初期条件、一意性を返す。縮小性を入力に残していない。確定ログは `logs/mild-fixed-point-final.log`。

rootが宣言を独立に通常の式へ戻して、原稿1555–1600行との対応、原稿のsum normと実装のmax normの比較、初期ノルム半径から決まる共通時間を確認した。詳細は `mild-local.md`。全時間区間への延長と古典解・Hölder評価も後続の構成で閉じた。

## 全区間のmild存在と一意性（追加）

`MildGradientBounds` は実mild式から実勾配ノルムの線形Volterra評価を導き、既存の積分評価へ結線した。`HeatRestart`、`MildGluing`、`GlobalMild` は解の制限・連続貼合せ・積分式保持・固定時間幅による有限延長を実証する。`MildUniqueness.exists_unique_global_mildSolution` は全[0,1]における指定C1クラスの唯一のmild解を返す。初期データ、fのbounded global Lipschitz性、ν>0以外の存在や延長の仮定はない。確定ログは `logs/global-mild-build.log` と `logs/mild-uniqueness-build.log`。これはmild解の一意性である。さらに `ParabolicClassicalExistence` が同じ解の古典式/Hölder評価を証明し、`ParabolicActualFeedback` が実ゲーム座標と全feedback集中へ戻している。
