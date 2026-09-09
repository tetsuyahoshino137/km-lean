# Taylor 展開と一段階ノイズ誤差

唯一の基準は `260908main5.tex`、1670–1683行。ここでは PDE 解の存在を仮定の奥へ隠さず、
実際の関数と微分が必要な正則性を満たす場合の解析的含意を証明している。
PDE の存在・全体の比較補題の完了とは区別する。

`KM/TaylorHolder.lean` の `spatial_taylor_holder` は、C² 関数 f の
実際の二階 Fréchet 微分 M=D(Df) が全空間で β-Hölder であれば

    ||f(x+δ)-f(x)-Df(x)δ-(1/2)M(x)(δ,δ)|| ≤ H||δ||^(2+β)

を導く。三階微分は要求しない。証明は線分上の関数から二次多項式を引き、
導関数と関数に平均値不等式を二回適用する方法である。
原稿の積分剰余とは別証明だが、原稿で指定されていない定数Cの範囲で同じ必要評価を与える。
`temporal_taylor_holder` は閉時間区間上の実際の片側を含む微分から
一次時間剰余を評価するので、端点の外側に解が存在するという仮定を追加しない。

`noise_displacement_norm_le` は h≤1 と有界なドリフト・ノイズについて
||hb+ν√h ξ||≤(B+νM)√h を証明する。
`parabolic_remainder_scale` と `spatial_noise_taylor_bound` は、ここから
剰余の時間刻みを正確に h^(1+β/2) へ変換する。
これらは基準点x、ドリフトb、実現したノイズξに一様な点ごとの評価である。

`KM/LaplacianTrace.lean` では、共分散による二階項の縮約
Σ_j M(e_j,e_j) が実際の Mathlib の Euclidean ラプラシアンに一致することを証明し、
そのノルムを d||M|| で評価する。別の二階作用素へ定義し直していない。

`KM/ConsistencyAlgebra.lean` は、時間をt+hからtへ移すときの値・勾配・Hessianの誤差、
ドリフトからのh²二次項、空間剰余をすべて保持して足し合わせる。
h²≤h^(1+γ)（0≤γ≤1、h≤1）として吸収する前に、その項を明示している。

`KM/OneStepConsistency.lean` の `mean_spatial_noise_taylor_bound` は
実際の有限確率質量 `DiscreteProb.mean` で上の空間剰余を平均し、同じ一様上界を導く。
`conditional_spatial_taylor_bound` と `conditional_one_step_consistency` は、
actual prefixLawの第一・第二モーメントを代入し、時間評価も結合した。
PDE 恒等式の利用と後退・前進再帰への接続は別工程である。

`KM/IndexedOneStep.lean` は任意の有限座標集合Dへ同じ証明を拡張する。
`conditional_one_step_consistency_on` の定数は

    C = Ht + Hd B + ν² |D| Hm/2 + HM B²/2
        + Hs (B + ν√|D|)^(2+β).

HsはHessianの空間Hölder定数、Htは時間微分の時間Hölder定数、
Hd,Hmは勾配・Hessianの時間変化定数、HMはHessian一様上界である。
全て先に固定し、prefix・位置x・||b||≤Bの選択・時間刻みhに依存しない。
`adapted_one_step_consistency_on` は x,b を全prefixに依存する任意の関数として取り、
実際の条件付き分布の支持上で両者が凍結することを証明して同じ評価を返す。
ノイズ空間や情報を制御に依存させていない。

実行ログは `taylor-holder-build-6.log`、`laplacian-trace-build-1.log`、
`consistency-algebra-build-1.log`、`one-step-consistency-build-1.log`。
各ビルドはexit 0。表示した主要宣言の推移的公理依存は標準3公理のみ。

原稿712–732行の比較補題は任意のfiltered probability spaceを扱う。
現在の主定理への接続は、必要な特殊形である有限fair-bit treeを優先し、
全prefix履歴に依存する任意の適合的制御を扱う。
これを一般のfiltered space全体の補題や、Markov制御だけに限定した結果と混同しない。

追加の確定ビルドは `logs/one-step-consistency-build4.log` と `logs/indexed-one-step-build5.log`、いずれもexit 0。
一般D版のLaplace縮約・係数計算・全履歴版を含め主要全宣言は標準3公理のみ。
