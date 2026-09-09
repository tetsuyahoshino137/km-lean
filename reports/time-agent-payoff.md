# payoff extensionからactual w−Gqとgood-set評価への接続

実装: `KM/TimeAgentPayoff.lean`。読み取り専用原稿 `260908main5.tex` 554–625、903–930行に対応する。`TimeAgentFeedback` の実際のstrategy、Z、X_N、w、priorを使い、`PayoffExtension` の実際のpayoffPolynomialおよびgから構成されたVを接続する。

## 閉じた内容

| 原稿行 | 宣言（namespace `KM.TimeAgentPayoff`） | 実証 |
|---|---|---|
| 566–574 | `coordinateError`, `coordinateError_bound` | 任意のbehavioral xと全経路・全座標でactual V(X_N)−V(Z)の絶対値≤Lν‖W_N‖。LipschitzWith L Vとν≥0からEuclideanノルムで導出。hnoiseを仮定に受け取る形ではない。 |
| 554–557 | `extension_at_Z` | Zのblock simplex性を使い、cutoff extension Vとactual payoffPolynomialがZ上で一致する。 |
| 558–564 | `prefixMean_sub`, `feedback_sub_polynomial_mean` | actual feedback差を条件付きnoise displacement−2ηxに分解する恒等式。 |
| 429–455、558–563、903–920 | `opponentProduct_eq_subtype`, `opponentBelief`, `opponentBelief_probability`, `opponentBelief_eq_prefixProduct` | actual commonPriorに条件づけた全相手action profile上のq_iを有限商で定義し、確率性を証明。q_iは共通pathを平均するため一般に相関を許す。NoisePriorの条件付き積恒等式からprefixMean[∏Z_j]表示を導く。 |
| 554–563、903–920 | `baseEvaluation`, `baseEvaluation_eq_polynomial_mean` | G_iq_iをgの全相手profileにわたる有限和として定義。actual G_iq_i=prefixMean[payoffPolynomial(Z)]の一致。 |
| 575–625 | `actual_feedback_good_bound`, `actual_feedback_sub_Gq_good_bound` | actual ‖w_i(t,x)−G_iq_i(t,x)‖∞≤s+2ηを、同じstrategy-independent goodSet上で全xについて証明。noise envelope、prior identity、simplex正則化の未証明仮定は残さない。 |
| 583–625、926–930 | `exists_fixed_extension_all_finite_problems` | gからV,Lを先に一度選び、その後の全N>0、ν≥0、η≥0、s>0に対してfeedback均衡存在、actual priorのall-good mass≥1−nLν√d/s、actual w−Gq上限ノルム評価を同時に証明。 |

統合定理は `Analysis.exists_payoff_extension g` を実際に適用する。従ってVの存在、global Lipschitz定数の存在、simplex上のpayoff一致は条件付き仮定へ移していない。補助定理では再利用可能にするため個別VのLipschitz性と一致性を引数とするが、統合定理がその入力を構成済み定理から満たす。V,Lの存在量化がN,ν,η,sの全称量化より外にあり、原稿のデータ固定順序を守る。

## 範囲と未完事項

この結果は **有限feedback問題とgood-type評価の局所構成** である。PDE解・Taylor誤差・noise comparison・feedback action-law diameter収束・realizationによるelaborationのBNE実装・主定理全体の証明ではない。それらの未証明入力を本定理の仮定へ隠してはいない。

数学的誤りはこの局所対象範囲では見つかっていない。有限prefix商という別表現で原稿の条件付き期待値を実証し、標準的な有限和の線形性と真のjoint opponent beliefの接続を補った。測度論condExpとの同一視は主張していない。

実装上、opponent subtypeのDecidableEqを既存多項式と整合させる必要があった。qの確率性は有限積・有限和から直接証明し、表示上のFintype差を数学的仮定で回避していない。

検証:

```
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.TimeAgentPayoff
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/time_agent_payoff_audit.lean
```

全11 theoremを監査。`logs/time_agent_payoff_build.log`、`logs/time_agent_payoff_axioms.log`。追加数学公理・sorryAxなし。依存公理は標準のpropext、Classical.choice、Quot.soundのみ。
