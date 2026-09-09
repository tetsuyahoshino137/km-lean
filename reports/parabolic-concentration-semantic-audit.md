# 放物型方程式と feedback 集中の意味監査

監査対象は現行 `260908main5.tex` と現行 Lean 定義・証明である。旧版、過去の報告、他のエージェントの結論を正しさの根拠には用いていない。原稿と参照資料は変更していない。

## 結論と範囲

`KM.Analysis.exists_global_classical_mildSolution` と `KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration` は、主定理が実際に使用する滑らかなコンパクト台を持つ payoff extension と、実際の有限 Rademacher noise tree に対して、要求される解析と全 feedback 均衡の一様集中を述べている。監査した接続に数学的な不整合は見つからなかった。正則性、解の存在、一様誤差、均衡の存在を最終宣言の未証明仮定へ移してはいない。

一方、原稿 `lem:parabolic`（659 行）の非コンパクトな一般初期値までの古典解・Hölder 正則性、`lem:finite_noise_comparison`（713–732 行）の任意の filtered probability space・任意の有界独立 noise・近似 response 誤差を含む一般形を、今回の最終宣言がそのまま検証したとはいえない。これらは未検証の一般化として維持する。実際の主定理用の特殊形を別証明で閉じることとは区別する。

## 実際の微分と PDE

`BoundedC1.lean` の空間は、単に二つの任意の有界関数を並べたものではない。値と線形作用素の各成分が一様連続であり、全点で `HasFDerivAt` により後者が前者の本当の Fréchet 微分である、という閉部分空間である。`C1Evolution.lean:91` の `C1Path T` はこの Banach 空間への `C([0,T], ·)` である。

`ParabolicTimeVector.lean:15` の `boundedC1_gradient_eq_fderiv` は、この実際の微分との同一性を取り出す。`parabolicTimeVector_eq`（24 行）はその空間微分の trace を Mathlib の `InnerProductSpace.laplacian` と同一視し、順時間の右辺が

\[
D u\,f(u)+(\nu^2/2)\Delta u
\]

であることを示す。ただし右辺を定義しただけでは時間微分の証明にならない。この点は `MildTimeVectorRegularity.mildSolution_actual_classical` が別に実際の `HasDerivWithinAt` を証明しており、最終古典解定理はその結論を返す。空間 `ContDiff ℝ 2` も同じ解について証明しているので、微分不能点で全域関数 `fderiv` が既定値を返すことを利用した空虚な PDE ではない。

`ParabolicTransport.lean` の座標変更は有限次元 Euclidean 空間間の線形等長同型である。二階微分とラプラシアンの移送は、実際の直交正規基底による trace の式を使う。`ParabolicTimeReversal.lean:56,106` で時間反転の微分と PDE を別々に証明し、後退時間では

\[
\partial_t v + Dv\,f(v)+(\nu^2/2)\Delta v=0,\qquad v(1,x)=V(x)
\]

となる。符号と係数は原稿 648–653 行、1558–1564 行の式に対応する。

## 全時間・全空間・端点・一意性

`ParabolicClassicalExistence.lean:91` の最終定理は一つの `u : C1Path 1` を選び、初期値、全時刻の二階空間連続微分可能性、全時刻・全空間点の時間微分、任意の `0 < β < 1` に対する一様評価、一意性を同じ `u` に対して返す。

時間の添字は `Set.Icc 0 1` であり、0 と 1 を除外していない。端点での微分は閉区間に沿う `HasDerivWithinAt`、内部では通常の微分に対応する。`extendC1Path` は区間外で端点へ固定する延長であるが、時間微分の主張は常に閉区間に制限される。区間外の固定延長に対する PDE の時間微分までは主張しない。

`GlobalParabolicBounds`（同ファイル 21 行）は全空間点について値・勾配・Hessian・時間微分を一つの定数で押さえる。Hessian と時間微分は空間で β-Hölder、時間で β/2-Hölder であり、時間差の評価は任意の二時刻に対するもの。原稿 659、666–668 行で必要な全空間・全 branch の評価を弱めていない。勾配と値の時間 Hölder 評価も併せて返す。

大域存在は `GlobalMild.lean:86` において、証明済みの初期データに依存するノルム上界、共通の正の再開時間、有限回の接合から全区間まで構成している。大域解や継続可能性を入力としていない。`MildUniqueness.lean:144` は任意の連続 C1 mild solution との一意性を証明する。これは原稿 659 行に明記された一意性のクラスと一致する。任意の別の弱解概念に対する一意性への拡張は含めない。

## 正則性を仮定に隠していないか

最終古典解定理の解析入力は、次元、正の粘性、有界な globally Lipschitz drift、実際の bounded C1 初期値、およびその初期値が滑らかでコンパクト台を持つことだけである。解や Hessian、時間微分、Hölder 定数を入力しない。`GlobalParabolicBounds` は最終定理の結論である。

固定点は実際の Gaussian heat semigroup と Duhamel 積分の mild equation (`MildFixedPoint.lean:215`) に対して構成する。空間 Hessian、時間 Hölder、時間微分を与える各中間定理は、この実際の mild equation から順に証明している。一般の `f` を微分可能とする入力はなく、有界性と Lipschitz 性を使う。

`ParabolicFeedback.lean` や `FeedbackComparison.lean` の中間定理に明示された微分・PDE・局所整合性の仮定は、一般的な条件付き中間命題として妥当である。最終 `smooth_payoff_feedback_concentration`（41 行）は `exists_global_classical_mildSolution` を呼び、同じ解の実際の微分と全評価をこれらに渡している。したがってその仮定群は最終利用者には残らない。

## 同じ比較解、定数の順序、全 feedback・全履歴

`smooth_payoff_feedback_concentration` の量化順序は、固定 `V,ν,η`、次に一つの比較関数 `v` と定数 `C`、次に任意の正の許容誤差 `ρ` と最低値 `Nmin`、最後に十分大きな `N` である。解を均衡・履歴・離散化の度に選び直していない。β=1/2 の一つの正則性定数を固定してから、全 `N` に対する半径と直径の収束を証明する。`C` は固定データ `V,ν,η` と次元に依存してよく、`η→0` や `ν→0` に一様という別の主張は含まない。

`feedbackRadius` は実際の全 feedback 均衡の canonical law からの TV 距離の上限、`feedbackDiameter` は実際の全二均衡間の TV 距離の上限である。定理は両者の収束と、選んだ同じ `N` での各全称評価を返す。`FeedbackCandidates` の非空性も結論にあり、空集合の上限を用いて集中を自明化していない。0 番目の列の便宜的な値は、正の十分大きな `N` の主張に影響しない。

`FeedbackComparison.lean` の実際の backward 比較は、全 prefix に依存できる実際の戦略に対して、全時刻と全 noise path を量化する。`Y_k=v(t_k,X_k)` や Markov 戦略を仮定していない。実際の条件付き期待の tower と one-step 展開を使って差を評価する。有限 Rademacher 木の全 branch が対象であり、確率の小さな履歴を除外しない。主定理の exact feedback response を用いるため、原稿の近似 response 誤差に相当する値は 0 である。最終定理の許容誤差 `ρ>0` はこの response 誤差とは別である。

canonical law は `N` ごとの `canonicalLaw N ν η v` であり、同じ `v` と同じ noise tree 上の再帰から構成される。初期値は主定理どおり 0。全 path を共通にしたまま各プレーヤーの date を条件付き独立に選び、action 確率の積を path 平均の内側に置く (`FeedbackDiameter.lean`)。原稿 681–687、738 行の相関を保持している。この段階は canonical law の列自体の収束や、一つの `N` に依存しない極限 law の存在を主張していない。

## 主定理で選ばれる V との照合

`PayoffExtension.lean:47,63` は実際の多人数 payoff polynomial を product of action simplexes の近傍で保つ滑らかな cutoff を構成し、コンパクト台、正の大域 Lipschitz 定数、全階微分の有界性と一様連続性を証明する。この `V` は `g` から `N,ν` や実装精度より先に選ばれる。原稿 397–403、903–909 行の cutoff と同じ役割である。

`ParabolicData.lean:33` の `smoothCompactC1` はこの `V` と実際の `fderiv V` から bounded C1 初期値を作り、一様連続性・有界性・微分の同一性をコンパクト台と滑らかさから証明する。初期値の正則性を新たな未検証データに置き換えていない。

`TimeAgentPayoff.lean` は同じ action-block Euclidean 座標上の `V` を使用する。`FeedbackIdealScores.lean:182` の `generic_fixed_extension_ideal_scores` も、good correction の構成を通じて同じ種類の固定 `V` の `ContDiff ℝ ∞` と `HasCompactSupport` を結論として選ぶ。したがって解析の滑らかなコンパクト台という特殊化は、主定理の実際の初期値をすべて覆う。一般非コンパクト初期値の古典解正則性が未検証であることは、この接続の欠落にはならない。

## 実行確認と分類

`logs/parabolic-semantic-audit.log` に、最終古典解、一意 mild solution、全域評価、実際の全 feedback 集中、payoff extension、ideal score 構成の再帰的公理出力を記録した。Lean 4.24.0 で実行は終了コード 0、6 宣言すべての依存は `propext`, `Classical.choice`, `Quot.sound` のみである。これらの公理依存の検査と上記の数学的意味監査は別の確認であり、Lean の通過だけから原稿との対応を推定してはいない。

- 誤り: 監査対象の主定理用の範囲には見つからなかった。
- 通常の省略: `HasDerivWithinAt` と時間反転、線形等長座標変換などの対応は上記の既存証明で明示されている。
- 別証明・範囲の特殊化: 主定理の smooth compact cutoff と実際の有限 noise tree から、一般確率空間の比較補題を経由せず必要な集中へ直接進む。
- 未検証: 非コンパクトな一般初期値の全古典正則性、任意の filtered space と一般 noise、近似 response 誤差を許した一般比較補題。
- ライブラリ障害: この監査対象の最終接続を妨げるものはない。
