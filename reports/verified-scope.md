# 検証範囲と原稿の追加一般性

対象原稿は読み取り専用の `paper/260908main5.tex` のみ。2026-09-09、現行 Lean 宣言と既存の意味監査を照合して作成した。原稿や Lean ソースは変更していない。

**更新時点で `KM/MainProof.lean` の build3 は成功した（exit 0、7608 jobs）。** `KM.outcome_determinacy`、`KM.mainTheoremStatement_proved`、`KM.corollaryStatement_proved` の再帰的公理依存は標準3公理のみで、`logs/main-proof-build3.log` を確認した。`KM.lean` に `import KM.MainProof` が追加され、`Audit.lean` に最終型・公理の出力も追加された。**第18回の全統合監査もexit 0で完了した（7612 jobs、3,138定理）。** 全型を出力し、全推移的公理は標準三公理のみだった。主定理の独立展開検査もexit 0。段階ごとの古い報告に残る「未完」は、その後の完成定理が当該入力を解消していれば現在の障害ではない。

## 主結果・定義

| 原稿 label・行 | 現行 Lean と確認範囲 |
|---|---|
| `def:elaboration` 79–83、`def:normal` 85–95 | `KM.Elaboration` は有限 I と有限 A_i を固定し、可算型、実 common prior、全型の正周辺、各 elaboration 内の有界 payoff を持つ。normality は当該型が現れる全正確率状態・全行動で厳密に u=g。追加状態を除外しない。可算和の収束を別途証明している。|
| `def:robust` 127–131 | `KMRobust` は全可算 elaboration を量化する。最終系を有限 elaboration だけに対する弱い robust 概念へ変更していない。|
| `thm:outcome_determinacy` 112–118 | `OutcomeDeterminacy` / `MainTheoremStatement` の最終目標は、原稿どおり全 ε,ρ>0 に対し、一つの有限 E、ε-elaboration 性、BNE 非空性、同じ E の**全 BNE 対**の全状態 outcome TV の実 `sSup<ρ`。genericity は実際の `exceptionalGames` の外という条件である。`KM.mainTheoremStatement_proved` がこれを証明し、MainProof build3で実行成功・標準3公理のみを確認済み。|
| `thm:main` 133–140 | `atMostOneRobust_of_outcomeDeterminacy` は上の正確な主結果から「robust な純粋 profile は高々一つ」を証明済み。存在するとは結論しない。`KM.corollaryStatement_proved` が generic 主結果へ接続し、主結果とともにMainProof build3で実行成功・標準3公理のみを確認済み。|
| 本文104行・763行 | 有限 E の actual BNE 存在は `FiniteBNE` で実証。`KM.SubsingletonPlayers.mainTheoremStatement_subsingleton` は任意の subsingleton I（空集合と一人を含む）の exact target を別に証明する。以前の `I=Unit` だけの結果に留まらない。|

最終 `MainProof` は `subsingleton_or_nontrivial I` で場合分けする。二人以上の構成は `[Nontrivial I]`、退化した人数は actual complete-information elaboration による全 outcome の一致を使う。最終の `PaperActionHypothesis := ∀ i, 2 ≤ card(A_i)` は**どちらの分岐でも維持**される。空の I ではこの条件は自動的に成り立つ。一般の一行動 player を含むゲームまで最終主定理を拡張したとはしない。

`exceptionalGames` は、原稿の pure tie H と、各 player の全相手 profile を列とする行列の retained determinant 零集合の和である。`KM.exceptionalGames_null` は他 player の payoff 座標を自由にした全 payoff 空間で、その実集合が Lebesgue 零集合であることを無条件に証明済み。主定理の genericity を「結論を満たすゲーム」という循環的定義へ変更していない。

## 幾何と Direct Belief Correction

| label・行 | 検証済みの範囲 | 原稿にあるが同じ一般性では形式化していない範囲 |
|---|---|---|
| `lem:null_zero_set` 1013–1018 | 任意有限個の実変数と非零実多項式の実零集合の Lebesgue 零性 (`KM.Geometry.mvPolynomial_zero_set_null`)。有限和の零性を実際の exceptional set に適用済み。 | この補題について必要な一般性の欠落はない。|
| `lem:polytope_hull` 1020–1025 | 任意 payoff matrix の有限 sign arrangement の weak cell について、実 extreme points の有限性とその convex hull が cell 全体であることを `CellVertices` で証明。 | 全ての有界 polyhedron を引数とする一般定理を新たに形式化したわけではない。必要な特殊形では Krein–Milman と有限 convex hull の閉性による別証明。|
| `lem:barycentric` 1027–1033 | 必要な finite sign cells に対し、actual barycenter の face chain の独立性・全域被覆・overlap 上の補間一致・連続貼り合わせを `ChainIndependence`, `FaceChainCoverage`, `ChainOverlap` 等で証明。 | 任意の finite polytopal complex、任意の各 face の relative-interior 点について一般 triangulation 定理としてまとめたものではない。|
| `lem:isotopy` / `cor:isotopy_correction` 1206–1219 | **定理文の全内容を検証済み。** 任意正整数 m,k（k=1含む）、G∉Z、G のみに依存する r,C>0、全 0<κ<r, Cκ≤1/2、全 λ≥2Cκ に対し joint-continuous R:Δ_k×closed-error-ball→Δ_k。全 ties を含む maximizer 集合等式、R(q,0)=q、支持包含を同じ R について返す。零集合性は上記別定理と合わせて閉じる。 | κ,λ に関する R の連続依存は原稿も要求せず、Lean も主張しない。許容 κ の正値条件は原稿どおりで、補正命題自体の欠落ではない。|

一般 polyhedron / complex の補助補題全体を未実装とすることと、その特殊形を使った **Direct Belief Correction の全命題の完成**は両立する。補正定理の仮定へ triangulation、coverage、overlap、simplex 値等の未証明数学を移したわけではない。Gram 座標で短い鎖も扱う実装は原稿の maximal simplex の正方逆行列とは別証明である。詳細: `geometry.md`, `direct-correction-audit.md`。

## Actuator と有限 feedback realization

`lem:actuator`（1338–1345、証明1351–1432）の単一 recipient の実構成は `KM.QuantileActuator.exists_uniform_actuator` で検証済み。型は有限 I、各有限 O_i,A_i、正周辺を持つ任意の有限元 prior p、既存の相異なる player R,C、recipient∈O_R、R,C の各二つの異なる high/low action、各 player の filler action を明示的に受け取る。他 player の行動数はこの局所宣言では非空で足り、全員二行動以上より広い。構成に新しい player は加えない。

任意の連続な全元戦略依存 target（recipient 自身の戦略入力を含む）で、全相手 **joint** profile 上の確率分布を値に持つものに対し、任意の raw output mass varpi>0 と精度 α,τ>0 を実現する。一つの実有限 E に対して全 BNE の同じ元戦略を target に代入した共同 TV<α を結論する。helper の tie での任意混合を残し、target を積分布に限定しない。共通 prior label を平均することで相関を保つ。全型の正周辺、各有限 E 内の payoff 有界性、実 BNE 存在、元 prior p/W、output prior と全残余質量を構成から証明する。

`exists_uniform_actuator` 自体は任意の base payoff g を元型に全状態で指定する。原稿(ii)の「元型の利得表を自由に変更しても helper 計算を保つ」という部分は、これだけの結論を読み替えるのではなく、実 zero-original component と `FiniteComponentMerge` の任意 global original payoff table、helper numerator の正の倍率、同じ merged BNE の全 component への restriction 定理で実証している。bad type の各 block 専用表は `FeedbackMergedPayoff` / `FeedbackActuatorNumerators` でこの自由性を実際に使う。全ゲーム列で helper payoff の共通上界は要求・結論しておらず、原稿の有界性も各 E 内の条件である。

| `prop:feedback_realization` 222–286 / 1438–1503 / 1543–1545 | 現行の到達範囲 |
|---|---|
| 実ゲーム列・retained prior | `KM.FeedbackRealization.exists_actual_feedback_realization` は **actual time-agent PrefixType と actual commonPrior**、全 player 共通の集合 S、λ>0、連続確率 target r と binary target q、literal encoding を引数として、一つの actual finite E_l 列、元型の単射、p/(1+Λ_l)、全 good 型の exact normality、全 l の BNE 非空、actual raw numerator→idealScores の全 BNE 一様近似を返す現行最終宣言。分子近似を外部仮定にしていない。その一般入力 r,q,encoding は前段の `FeedbackIdealScores` から供給される。この実構成はMainProof build3の依存に含まれ、同ビルドで実行確認済み。第18回全統合監査でも成功を確認。|
| (a) added mass | actual noise wrapper は S=`GoodTypes.goodSet L ν s`、λ=2C(s+2η)。実有限 prior の good-event 評価から Λ_l≤Dκ+(K−1)ε*+τ_l、τ_l→0。κ=s+2η>0、ε*=nLν√d/s、D=2nC、K=1+n(m−1)。固定 output mass は消えず、Λ_l→0とは主張しない。|
| (b) normality | 上記 exact normality と retained prior を `ActualStateDecomposition` / `ActualNumeratorCompletion` が実 normal-event probability≥(1−ε*)/(1+Λ_l)≥1−ε*−Λ_l へ結ぶ。主定理用の特殊形で必要な内容を扱う。|
| (c) every BNE limit | 実分子の一様収束、同じ H の連続性・全 tie maximizer 一致から、任意の actual BNE 列の任意 strict 部分列極限が actual feedback equilibrium となる局所定理は `ActualImplementationLimit` にある。固定 N で全 BNE への一様化は `Compactness` / `Completion` が証明。実 realization と H の供給は実行成功した `KM.mainTheoremStatement_proved` で閉じている。completion 単体は引き続き明示的条件付き定理であり、未証明の入力を隠して無条件命題にしていない。|
| (d) robustness transfer / Stage 6 | 原稿の一般命題(d)、すなわち任意の T,P,w,S_i と robust a から feedback equilibrium に指定確率下界を与える独立の完全定理は、現行 KM ソースで確認できない。実全 outcome の χ 分解と数値不等式、主定理から robust 純粋 profile の高々一つという系は別途検証済みだが、それらを(d)全体の完成としない。主結果は(d)を経由しない。|

**一般 realization 命題全体として未形式化の範囲:** 任意の異なる有限 T_i と任意の positive-marginal prior P、任意連続 w、異なる S_i、κ=0で good output block を省略する分岐、および一般形の(d)。汎用 merge/利得計算は異なる O_i,S_i を許すが、これを actual feedback realization の存在宣言の一般性と混同しない。actual family は I と各 A_i が Nontrivial の範囲であり、退化人数を actuator 自体に処理させず最終主定理で別証明する。

## 有限 prior・feedback・良いタイプ

`lem:prior_identity`（429–455）の主定理用実情報構造は `NoisePrior` で定義済み。全 fair-bit path と player ごとの独立一様 date を戦略を固定する前に選び、観測 prefix profile へ pushforward する。すべての prefix type の到達可能性と正周辺、実確率分布性を証明する。条件付き相手共同確率は E[∏_{j≠i}Z_j | prefix] のままであり、積を条件付き期待値の外へ出さない。`FiniteDates` の sum/product 恒等式自体は任意有限 date/path の重みにも使用可能だが、任意のノイズ木の情報構造を生成する存在命題まで作ったわけではない。

`def:feedback_equilibrium`（193–200）の有限単体積上の support 条件は実際の連続評価の fixed point から非空性を証明済み (`FeedbackExistence`)。`TimeAgentFeedback` は実 prior、実 prefix 評価 w、実 Z、実 full-date action law μ とその確率性・連続性を構成する。η>0 の正則化反応については一意性、射影同定、Lip 1/(2η) を証明し、player block を結合した実 drift は norm≤√n。この反応の一意性と finite feedback / BNE の一意性を混同しない。

原稿554–625、926–934の good set は strategy を含まない E[Lν‖W_N‖ | prefix]≤s として実装。E‖W_N‖²=d、Cauchy–Schwarz、finite Markov、tower、uniform date、player union から actual all-good mass≥1−nLν√d/s。`TimeAgentPayoff.actual_feedback_sub_Gq_good_bound` と `GoodTypeCorrection` が actual V の Lip と payoff polynomial との一致から実 w−Gq bound≤s+2ηへ接続する。古い `analysis-semantic-audit.md` で未接続とされた hnoise はこの後続結果により主定理用には解消済み。

## PDE・熱作用素・有限ノイズ比較

| label / 箇所 | 主結果へ接続した検証範囲 | 追加一般性として未検証の範囲 |
|---|---|---|
| `lem:parabolic` 658–668 | `KM.Analysis.exists_global_classical_mildSolution` は任意有限次元 d、有界 globally Lipschitz drift f、ν>0、**smooth compact support の actual bounded C1 初期値**から、全[0,1]の一つの actual mild/classical solution、全空間 C²、端点込みの時間 `HasDerivWithinAt`、実 Laplacian、全0<β<1について global Hessian/time-derivative Hölder、continuous bounded C1 mild class 内の一意性を証明。time reversal/等長座標移送も `ParabolicTransport*` が実証。| 原稿659行の非compactな一般初期値（全階微分 bounded uniformly continuous）までの古典解・全 Hölder 結論をまとめた一般 lemma は未形式化。一般 bounded C1 初期値からの global **mild** 存在一意性はより広い範囲で既にあるが、それをこの一般古典正則性と同一視しない。|
| 1577–1584,1611–1654 熱評価 | 実 Gaussian 法則・実 Bochner 積分、C1 強連続性、j=1,2,3 の実空間微分・特異 scaling、Hölder 入力からの改善を証明。Duhamel の二階微分は measurability / integrability / 積分下微分を実証。全空間・全近傍の支配を仮定に逃がしていない。| 原稿の全 j≥1 を量化した arbitrary-order Gaussian derivative bound は未形式化。主定理に必要な j≤3 で閉じる。PayoffExtension の初期 V 自体の全階微分有界性・UC は別に全階で証明済み。|
| `lem:finite_noise_comparison` 712–734 | 実 fair-bit tree、任意の全 prefix 履歴に依存する actual controls、実条件付き期待値、h=1/N、同じ noise path の cancellation、実 sup error recurrence と finite Gronwall を証明。actual feedback の exact response、x₀=0について PDE 比較へ接続し全 path で一様。| 任意 filtered probability space、一般の有界独立 mean-zero covariance-I noise、filtration 全体に一様な lemma 全体は未形式化。近似 response 誤差 ρ を含む汎用 numerical / conditional 中間不等式はあるが、その一般確率空間版を閉じた最終比較定理はない。|
| `prop:uniform_diameter` 693–700 | `smooth_payoff_feedback_concentration` は主定理の smooth compact V、ν,η>0 を先に固定して、一つの comparison v と全 N の canonical law を使い、actual 全 feedback 均衡からの半径と全二均衡の直径の0への収束、任意許容誤差での十分大きな N、同じ N の feedback 非空を結論。PDE/regularity/diameter の未証明入力は残らない。| 定数がν→0、η→0にも一様という主張、canonical law 自身がN-independentな一つの lawへ収束する主張、feedback equilibrium 一意性は原稿でもここでは結論しない。|
| `cor:time_agent_diameter` 737–747 | 実 fair-bit tree / actual time-agent feedback の全 equilibria に対し、pathを固定した全 player の独立 date sampling と joint law のTVを有限和で接続。`actual_feedback_law_diameter_bound` は実解析データから C N^(−β/2) を証明。最終無条件 concentration wrapper は β=1/2 を固定して必要な収束を返す。| 任意 finite noise tree、任意 general drift と全 adapted exact solution を同時に量化した原稿の一般系そのものは未形式化。主定理用 exact feedback の特殊形と区別する。|

有限 fair-bit 木では全 branch が正確率であり、実際の比較は本当に全履歴を扱う。Markov control に縮めていない。Gaussian の PDE semigroup と finite Rademacher increments は別の実測度・分布として構成され、Gaussian 近似や弱収束を仮定して同一視しない。第一・第二 conditional moment と actual Taylor remainder による比較で接続する。

主定理で必要な V は `KM.Analysis.exists_payoff_extension_neighborhood` により実際の有限ゲームから smooth compact cutoff として得られる。したがって PDE の特殊化は、その実データを覆う。ν,η,V と同じ PDE 解を固定した後に N を選び、N を固定した後に actuator 精度列 l を選ぶ。定数が固定 N の後の全 BNE・全履歴・全実装精度に一様であることと、全パラメータ同時に一様であることは区別する。

## 完成用の論理と実全 outcome

原稿793–852、926–962に対する `KM.actual_time_agent_completion_from_uniform_numerators` は実列 E_l の prior/normality/mass/uniform numerator/H 等を明示入力とする条件付き中間定理として既に検証済み。この中間宣言自体は条件付きだが、必要な実入力は実行成功した `KM.outcome_determinacy` / `KM.mainTheoremStatement_proved` で供給済みである。第18回の全統合監査でも、これらを含む全3,138宣言が標準三公理のみであることを確認した。

固定 N で全 BNE 列の部分列極限条件から、全 BNE にわたる一様近接を compactness で得る。選択されなかった index は finite BNE 存在で補充し、特定の均衡選択だけの性質へ弱めない。元状態以外の**全追加状態**をχに含め、actual full outcome=(original outcome+χ)/(1+Λ)、χ≥0、Σχ=Λを実有限和から証明する。Λ=0も含め TV≤Λ/(1+Λ)。全対の距離 bound から実 sSup≤7ρ/8<ρ を導き、同じ有限 E を選ぶ。

## 判定と参照

この照合で、主定理用の特殊化と原稿の命題の間に新たな数学的誤りは見つからなかった。「一般宣言が未実装」は「原稿が誤り」を意味しない。finite sign geometry、smooth compact data、actual finite noise へ限定した別証明で主結果の必要経路を閉じる設計である。原稿139行の `Theorem~ref{thm:main}` の自己参照は、既存主宣言監査で指摘された**参照ラベルの誤記**であり、数学的反例ではない。

今回直接確認した主要ソースは `Targets`, `Model`, `SubsingletonPlayers`, `MainProof`, `PolynomialNull`, `Genericity`, `BeliefCorrection`, `DirectBeliefCorrectionProof`, `CellVertices`, `CellFaces`, `CellBarycenters`, `QuantileActuatorRealization`, `FeedbackActuatorNumerators`, `FeedbackRealization`, `ParabolicClassicalExistence`, `ParabolicActualFeedback`, `ConditionalComparison`, `FeedbackComparison`, `FeedbackDiameter`, `NoisePrior`, `NoiseMoments`, `TimeAgentPayoff`, `GoodTypeCorrection`。既存の詳細意味監査と宣言名を読み合わせ、未確認の一般定理を推測で完証扱いしていない。

主要な関連報告: `main-proof-declaration-semantic-audit.md`, `direct-correction-audit.md`, `geometry.md`, `quantile-actuator.md`, `finite-component-merge.md`, `feedback-merged-payoff.md`, `feedback-realization.md`, `parabolic-concentration-semantic-audit.md`, `heat-smoothing-audit.md`, `heat-holder-bootstrap.md`, `completion-parameter-semantic-audit.md`。局所 build・recursive axiom 結果は各報告と対応ログにある。原稿と宣言の意味照合自体は独立した数学的読解であり、TeX の自然言語全体との意味同値が kernel で証明されたという主張ではない。
