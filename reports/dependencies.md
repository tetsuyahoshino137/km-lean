# 原稿と形式化の対応・依存関係

唯一の基準原稿は `260908main5.tex`、SHA-256
`602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806`。
行番号はこの版のもの。**一般の有限人数に対する主定理・系の証明は完成し、MainProof build3で実行成功**。
中間定理の条件は最終証明内で供給済み。最終宣言の公理は標準三公理だけで、原稿の条件以外に未証明の数学的仮定はない。
統合監査の最新結果はverification.md、特殊形の範囲はverified-scope.mdを参照。

| TeXラベル・行 | Lean宣言／ファイル | 検証範囲と残る依存 |
|---|---|---|
| モデル、69–104 | `BaseGame`, `Elaboration`, `KM/Model.lean`、`Elaboration.bne_exists_of_paper_actions` | 可算タイプ、共通事前、正周辺、内部有界性、タイプ別BNE。確率和と期待利得の収束、および一般有限elaborationのBNE存在を証明。 |
| `def:normal`, `eq:exact_normality`, 85–95 | `Elaboration.IsNormal`, `IsEpsilonElaboration` | 全正確率状態・全行動で一致。追加状態も含む。 |
| `eq:action_distribution`, 98–101 | `Elaboration.outcomeMass`, `outcome_total` | 全状態上の分布。非負、総和1を証明。 |
| `def:robust`, 127–131 | `KMRobust` | 全可算elaborationに量化。定義を実装。 |
| `thm:outcome_determinacy`, 112–118 | `KM.mainTheoremStatement_proved`, `KM.outcome_determinacy`, `KM/MainProof.lean` | 原稿の正確な目標命題を証明。任意有限人数、同じ有限ε-Eの全BNE、実全outcomeのsSup<ρ、BNE非空。追加の未証明入力なし。 |
| `thm:main`, 133–140 | `KM.corollaryStatement_proved`, `KM/MainProof.lean` | 完成した主定理から、可算タイプを含むKMRobustの純粋profileが高々一つと証明。主定理の仮定を外部入力に残さない。 |
| 高々一人の場合、763 | `SubsingletonPlayers.mainTheoremStatement_subsingleton`, `corollaryStatement_subsingleton` | 任意subsingleton I（空集合含む）で主定理・系を無条件で証明。本文の行動数2以上を保持。実complete-information EとBNEを構成し全BNEの直径0を証明。 |
| `eq:row_list`, `eq:exceptional_set`, 981–1007 | `Geometry.RowLabel`, `RowSelection`, `exceptionalSet`, `exceptionalGames` | 恒等0多項式除外とHを保持。全相手プロファイルを行列列に取る。 |
| `lem:null_zero_set`, 1013–1017 | `mvPolynomial_zero_set_null`, `exceptionalGames_null` | 多変数多項式零集合から全利得空間のZ零性まで証明。未証明の零性仮定なし。 |
| `lem:polytope_hull`, 1020–1024 | `weakSignCell_convexHull_extremePoints`, `KM/CellVertices.lean` | 主定理に必要なweak sign-cellに限り、頂点集合の有限性と凸包表示を完全証明。一般の多面体全体のlemmaを形式化したとはしない。 |
| `lem:barycentric`, 1027–1031 | `FaceChainCoverage`, `ChainOverlap`, `RectangularCoordinates` | 主定理に必要なsign-cell複体について、短いproper face-chainによる全被覆、Gram行列による重み、全鎖の重なりでの補間の一意性を証明。一般の任意polytopal complex全体ではなく必要な特殊形。 |
| `lem:isotopy`, 1206–1295 | `KM.Geometry.directBeliefCorrectionStatement_proved`、`DirectBeliefCorrectionProof.lean` | 原稿の完全な補題を証明。元の行列式Zの補集合上で共通κ0,C、固定λ、確率性・支持・同順位を含むBR一致・誤差0で恒等・共同連続性を満たす単一Rを構成。被覆・重なり・閉集合貼り合わせも閉鎖。 |
| `lem:actuator`, 1338–1429 | `Gate`, `Probe`, `CircuitApproximation`, `QuantileLabels`, `GateExtension` | 全tie混合の局所計算、回路近似とQ選択、shared label TVに加え、任意有限人数・有限clipped-affine networkのactual有限Eと再帰evalを構成し全BNE出力、全original normal、BNE非空、質量予算、fresh filler commitmentを無条件証明（`ManyGateInterfaces`）。own inputの実probeとnetwork同時配置、全BNEの1/Q誤差も証明済み（`ProbeNetworkInterfaces`）。Expr compilerと任意連続スカラー関数のactual同一E・全BNE一様近似も証明済み（`ProbeNetwork.exists_uniform_scalar_network`）。`QuantileActuator.exists_uniform_actuator` で任意連続相関targetの同じE・全BNE・全original normal・正確な質量を構成済み。mergeの全component同時BNE制限とraw正規化も完了。全block familyと実good/bad分子近似も閉鎖し、FeedbackRealizationで単一の実ゲーム列へ接続。 |
| `prop:feedback_realization`, 221–286, 1435–1517 | `FeedbackRealization.exists_noise_feedback_realization`, `ActualImplementationLimit`, `ActualNumeratorCompletion` | 主結果の実prefixタイプ・prior・共通good set・κ>0に必要な(a)(b)(c)を証明。実E_lの有限性、positive marginal、normality、全BNE分子誤差、任意列の全部分列極限を構成から供給。原稿の一般命題全体と(d)は未形式化。 |
| noise tree、343–381 | `NoisePrior`, `NoiseMoments`, `TimeAgentFeedback` | 戦略より前に固定されるP_Nと正周辺、有限prefixのtower・martingale差・共分散・E||W_N||²=dを実証。ZとX_Nを実構成し、連続feedbackの均衡存在、μ_Nの確率性と連続性も証明。`TimeAgentDynamics`で全中間時刻のX/Y再帰、任意prefix依存性、actual feedback均衡⇔離散応答を接続済み。連続時間filtrationへの同一視は主張しない。 |
| `lem:prior_identity`, 429–455、n人版894–920 | `NoisePrior.conditional_opponent_product_identity`, `prior_joint_action_identity` | 実際のP_N条件付き期待値をprefix条件付きのE[∏Z_j]へ同一視。積は期待値の内部に保持。各行動の利得和への線形性も証明。 |
| `eq:projection`, 405–423 | `KM/RegularizedResponse.lean` | 応答の存在、一意性、Euclidean射影の特徴づけ、global 1/(2η)-Lipschitzを証明。 |
| `eq:variational`, 483–523 | `KM/Regularization.lean`, `support_iff_eq_response` | 固定Yでの支持条件⇔VI⇔正則化最大化⇔x=f(Y)。係数2ηを保持。 |
| `eq:bad_mass`, `eq:small_feedback`, 554–625 | `GoodTypes.allGood_mass_ge`, `TimeAgentPayoff.exists_fixed_extension_all_finite_problems` | actual P_Nのgood mass≥1−nLν√d/s、全strategyのactual ||w−Gq||∞≤s+2ηまで無条件接続。V,Lをgから先に固定し、その後の全N,ν,η,sを扱う。qは相関を許す全相手profile分布。 |
| 良好タイプへの補正、618–625、1435–1467 | `GoodTypeCorrection.generic_fixed_extension_good_type_corrections` | generic gから共通κ0,C,V,Lを全Nより先に選び、actual q,wへ共同連続補正を適用。確率性・支持・全tiesのBR一致・固定λを保持、補正存在の入力は残らない。 |
| cutoff、382–400、903–909 | `KM.Analysis.exists_payoff_extension_neighborhood` | 実際の多重線形G、単体を含む開近傍上の一致、滑らかなV、全階微分の全空間有界性・UC、正のglobal Lip定数を構成。 |
| `lem:parabolic`, 658–659, 1555–1662 | `FeedbackDrift`, `BoundedC1`, `ParabolicNonlinearity`, `HeatContinuity`, `SingularKernel` | actual fのglobal Lip1/(2η)・有界性、C1完備性、N(u)の差評価・UC、Gaussian C1保存・縮小、実Gaussian畳み込み合成則、全時間強連続性、全有限次元の実密度微分L1・正時間C1平滑化評価、特異時間積分を証明。実局所mild解・全[0,1]mild解と指定クラス一意性は証明済み（`MildUniqueness`）。実heat微分j=1,2,3のHölder入力評価、時間増分評価を追加証明。actual Duの一様空間Hölderとactual N(u)の一様Hölderまで積分接続済み（`MildForcingHolder`）。実Gaussian generatorも閉鎖（`HeatGenerator`）。actual二階Duhamel微分・Hessianの全空間Holder/UC、actualmildの全tC²と共通Hessian有界/Holderまで証明済み（`MildSolutionHessian`）。u,Du,N(u)の時間Holderも証明済み（`MildSolutionTimeHolder`）。Hessian時間Holderと古典解への最終接続も閉鎖。`KM.Analysis.exists_global_classical_mildSolution` は同じ一つのactual解について全時間存在・指定mildクラス一意性・端点込み古典式・全0<β<1の共通全域bound/Holderを証明。原稿補題全体ではなく主定理用smoothcompact初期値の特殊形。 |
| `lem:finite_noise_comparison`, 712–732, 1669–1724 | 数値反復を `KM/FiniteNoiseBounds.lean` で分離 | actual prefix法の全履歴版one-step、誤差の確率的導出と実feedback均衡の後退・前進・制御評価は証明済み（`FeedbackComparison`）。PDE解の存在と正則性自体は主定理用smoothcompact初期で閉鎖。Fin dと元のplayer/action座標のisometry移送・時間反転も閉鎖（`ParabolicActualFeedback`）。任意filtered space全体の原稿補題ではなく、主定理に必要な有限fair-bit特殊形。詳細はfeedback-comparison報告。 |
| `cor:time_agent_diameter`, 737–747 | `KM/ProductTV.lean` | 任意有限人数のproduct-TV、共通経路と日付混合、L2制御上界から全候補sSupへの移送は証明。actual feedback比較から共通canonical lawへの半径・全sSup直径も証明済み（`FeedbackDiameter`）。そのPDE入力も `KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration` によるactual解の適用で閉鎖。 |
| `prop:uniform_diameter`, 693–700, 752–753 | `KM.ConditionalComparison.actual_feedback_law_asymptotics`, `exists_noise_size_for_completion` | 固定した実PDEデータから、全feedback集合のsSup半径・直径の0収束と任意ρに対するN選択を証明。それらの入力もactualclassical解・座標移送で閉鎖。固定smoothcompact V,ν>0,η>0からPDE証明を呼ぶ `smooth_payoff_feedback_concentration` を完成。 |
| 固定Nの一様性、793–811 | `extend_subsequence_selection`, `eventually_all_mem_of_selection_limits`, `fixed_level_uniform_tv` | 欠けた全指数へのBNE補充とコンパクト性により、十分大きい全l・全BNEの一様近接を証明。実装(c)の入力も最終構成から閉じた。 |
| `eq:full_outcome_decomposition`, 830–842 | `OriginalStateDecomposition.full_outcome_decomposition`, `actual_full_outcome_decomposition` | 実Eの全状態を分割してχを構成し、μ_E=(μ_N+χ)/(1+Λ)、χ≥0、Σχ=Λ、TV≤Λ/(1+Λ)≤Λ。Λ=0と全output状態を含む。 |
| 全supの上界、844–852 | `actual_time_agent_completion_from_uniform_numerators`, `mainTheoremStatement_proved` | 同じE_lの全BNE対の距離集合についてsSup≤7ρ/8<ρ。実装・解析の入力は最終証明内で全て供給済み。 |
| 選択順序、769–787, 926–960 | `choose_main_parameters`, `exists_implementation_index`, `KM/MainProof.lean` | gからκ₀,C,V,L、その後ε,ρ→s,η→ν→N→l。PDE存在・正則性・実装精度は証明済み定理から選び、Λ_l→0は使わずτ_l→0のみ使用。 |
| n人版、884–893, 1525–1545 | `QuantileActuator`, `FeedbackActuatorFamily`, `FeedbackActuatorNumerators`, `RealizationMassAccounting`, `MainProof` | 任意相関joint target、共通output label、同じmerged BNEの全block出力を実全状態配置から証明。m=max_i card(A_i)、K=1+n(m−1), D=2nC, εstar=nLν√d/sを最終証明で使用。 |

## 中間定理の入力を最終証明で閉じる箇所

`KM.actual_time_agent_completion_from_uniform_numerators` は明示入力を持つ中間定理である。最終 `KM.mainTheoremStatement_proved` には以下の入力を仮定として残していない。

| 中間入力 | 実際に供給する証明 |
|---|---|
| 補正r、理想評価Hの連続性・全tiesの最大化集合一致、bad target q/M | `FeedbackIdealScores.generic_fixed_extension_ideal_scores`。原稿通りg∉Zから構成。 |
| E_l、元型埋込の単射、有限性、全型の正周辺、全BNE存在 | `FeedbackRealization.exists_noise_feedback_realization`。実actuatorとfinite mergeから構成。 |
| 正規化prior、全状態の良好型normality、追加質量予算、τ_l→0 | 同じ実装定理と`RealizationMassAccounting.actual_noise_outputMass_bound`。消えるのは内部残余τ_l。 |
| 全BNEの一様分子誤差happrox、誤差→0 | `FeedbackActuatorNumerators.actual_numerator_error` と `FeedbackActuatorSequence`、その合成である`FeedbackRealization`。 |
| 任意BNE列・任意部分列極限のfeedback条件 | 上記happroxを`actual_time_agent_limits_of_uniform_numerators`へ適用。 |
| 実χ、全outcome分解、正常率 | `OriginalStateDecomposition`と`ActualStateDecomposition`。実priorとexact normalityから供給。 |
| PDE解・全域正則性・全feedback集中とN選択 | `ParabolicClassicalExistence`、`KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration`、`choose_main_parameters`。gから構成した同じsmooth compact Vを使用。 |
| 数値定数K,D,εstarと小ささ、最終l選択 | `MainParameterSelection`、`RealizationMassAccounting`、`ActualNumeratorCompletion`。 |

従って最終宣言は、IとA_iの有限性、各card(A_i)≥2、g∉同じZだけからOutcomeDeterminacyを証明する。全利得空間におけるZのLebesgue零性は `KM.exceptionalGames_null` として別途証明済み。

```mermaid
flowchart TD
  Z[明示的Zと零性] --> C[Direct Belief Correction]
  C --> R[実有限feedback実装・全BNE分子近似]
  A[任意相関actuator・同時merge] --> R
  B[有限BNE存在] --> R
  N[実prior・条件付き積・正則化] --> P[全時間PDE・全履歴比較]
  P --> D[全feedback集中・N選択]
  R --> U[固定Nの全BNE一様化]
  D --> U
  U --> T[全状態TV・sSup≤7ρ/8]
  T --> M[一般有限人数の主定理]
  M --> K[可算elaborationに対するKM頑健性の系]
```

この図の全経路はLeanの実行検証を通った。最終の型と再帰的公理依存の確認は `verification.md` と `main-proof-declaration-semantic-audit.md` を参照。
主定理に不要な追加事項（文献とのモデル同値のremark、実装(d)、説明用Example、コメントアウトされたrobust-is-Nash）は検証済みとしない。

## 実状態の分解と実装会計の追加

| TeX位置 | Lean宣言 | 検証範囲 |
|---|---|---|
| 1475–1491, 926–934 | `RealizationMassAccounting.actual_noise_outputMass_bound`, `normal_mass_KD` | 実noise prior/goodSetから任意人数のDκ+(K−1)εstarと正常率損失。blockfamilyの実和との一致はfamily側で接続。build4 exit 0。 |
| 830–842, 1481–1491 | `OriginalStateDecomposition.full_outcome_decomposition`, `full_outcome_tv_le`, `normality_mass_ge` | 実有限E、元埋込単射、元prior保持式から全追加状態を含むχを構成。Λ=0含む。 |
| 830–842, 926–934 | `actual_full_outcome_decomposition`, `actual_normality_mass_ge` | 元lawをactual time-agent lawに同一視、actual good massを使用。ActualStateDecomposition build3 exit 0。 |
