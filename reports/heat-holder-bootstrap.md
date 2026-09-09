# 熱作用素のHölder評価と高階微分

原稿1611–1654行の解析に必要な補助結果。PDE解の正則性全体の完了とは区別する。

- `GaussianHolder` は実Gaussian分布のα次モーメント（0≤α≤2）をJensenと実二次モーメントから評価し、任意Banach値の空間Hölder関数について ||P_t φ−φ||∞≤H d^(α/2)ν^α t^(α/2) を証明。
- `HolderInterpolation` は有界性とLipschitz性の補間、actual C1関数の値のLipschitz性、actual Du f(u) のHölder評価を証明。fの微分を要求しない。
- `GenericHeatSmoothing` は実際の一次kernel微分・優収束の証明を任意Banach値へ拡張。これはlinear/bilinear map値に再適用するためである。
- `HeatSecondDerivative`、`HeatThirdDerivative` は実heat semigroupの分割と実微分の積分交換から二階・三階微分の存在を証明。
- `HeatHolderSmoothing` は定数のsmoothed derivativeがゼロであることを実証し、差 φ(x−z)−φ(x) を含むcompensated integralを得る。||Dp_v(z)||=p_v(z)||z||/v とJensenからHölder入力の一次微分評価を閉じる。
- `HeatVarianceEstimates` は j=1,2,3 について実D^j P_v φに v^((α−j)/2) の正確な次数を持つglobal上界を返す。定数はd,α,Hだけに依存し、vに依存しない。

原稿はGaussianの任意階微分を用いて記述するが、実装では一次微分とsemigroup分割を反復する別証明を採る。主定理に必要なj≤3を検証したものであり、全j≥1の一般補題を完了とは呼ばない。

確定ログ: gaussian-holder-build2.log、holder-interpolation-build2.log、generic-heat-smoothing-build2.log、heat-second-derivative-build1.log、heat-third-derivative-build4.log、heat-scaling-build2.log、heat-variance-estimates-build1.log。全てexit 0、主要宣言の推移的依存は標準3公理のみ。

未完: 高階評価からHessianの空間Hölder評価への補間、実Duhamel積分への微分と評価の接続、時間正則性、古典PDE恒等式。これらは別工程で継続している。


## 実際のmild解への積分接続（追加）

`KM/MildSpatialTools.lean` はC1値Bochner積分の実微分を評価する連続線形写像を作り、点ごとのHolder上界を積分へ移送する。`KM/MildSpatialHolder.lean` は既証明の熱核微分評価を用いて、実Duhamel項に
`[D ∫₀ᵗ P_r F(t-r)dr]_α ≤ C ||F|| 2t^((1−α)/2)/(1−α)`
を証明する。時間0を含み、全空間・全0≤t≤1の共通定数を得る。

`KM/MildForcingHolder.lean` は実初期値のsmooth compact性から初期DuのHolderを証明し、実mild恒等式からDuのHolder、さらに実N(u)=Du f(u)のHolderを閉じた。drift fは微分しない。定数は固定連続pathの実sup normから取り、有限noiseサイズNは一切含まない。この初期値補題は主定理で構成するcompact cutoffに必要な特殊形であり、原稿の非compactな一般初期値全体をこの補題だけで証明したとはしない。

成功ログ: `mild-spatial-tools-build5.log`、`mild-spatial-holder-build3.log`、`mild-forcing-holder-build2.log`。主要printの推移的公理は標準3のみ。HeatのHessian補間は`heat-holder-repair.md`にも記録。actual二階Duhamel微分およびその時間評価は継続作業中。


## 二階微分と時間増分（さらに追加）

`MildSolutionHessian.mildSolution_spatial_hessian` は実mild解・smooth compact初期値のみから、全0<β<1に対して全時刻の実C²、実HessianのUCと共通全空間norm/Holder上界を証明した。初期Hessianは `InitialHessian.initial_hessian_data` で実際の二重微分から作る。積分下二階微分は `MildHessian` 群（詳細 `mild-hessian.md`）で証明済み。

`MildSolutionTimeHolder.mildSolution_exists_time_holder` は同じ実mild解の再出発恒等式から、u・Du・N(u)の全空間に一様な時間α/2 Holder評価を証明した。熱核部分のh^(α/2)と新しい積分部分のsqrt(h),hを保持してから共通指数へ移す。成功ログ `initial-time-holder-build2.log`（7411jobs）と `mild-solution-hessian-build1.log`（7404jobs）、主要printは標準3のみ。Hessian自身の時間増分の一般補助 `c1_restart_hessian_increment` も `hessian-time-increment-build1.log` で成功。actual解への適用・連続性はまだ別途build中であり、この時点では完了扱いしない。


## 古典解への閉鎖

`MildHessianTime` と `MildHessianContinuity` のactual適用も `mild-hessian-continuity-build2.log` (7416jobs)で成功。任意順序の時間対へは `MildTimePairs`（mild-time-pairs-build1.log、7419jobs）で変換。`ParabolicClassicalExistence.exists_global_classical_mildSolution` は実globalmild存在、一意性、実熱生成作用素、全空間/時間Holder、右微分から端点込み古典式への移行をすべて接続した。成功は `parabolic-classical-existence-build.log`、7426jobs、標準3公理のみ。一般主定理用の解析存在仮定はこの特殊形において閉鎖し、残る作業は元のゲーム座標への移送と全体への適用である。
