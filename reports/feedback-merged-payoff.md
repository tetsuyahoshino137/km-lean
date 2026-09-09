# 実合併ゲームの元の型の利得分子

唯一の数学的基準は読み取り専用の `260908main5.tex`。対象は 1452–1503 行（feedback realization の Stage 2–5）と 1535–1545 行（任意有限人数の共同出力）。原稿は変更していない。

## 完成した局所結論

`KM.FeedbackActuatorNumerators.actual_numerator_error` は、実際の有限 actuator 群から定義した `actualGame` の元の型について、任意の行動戦略 σ と全 i,t,a に

\[
|Z\,\operatorname{expectedPayoffNumerator}_{E}(\sigma,i,\operatorname{inl}t,a)
 -H_i(t,x)(a)|\le G\bigl(\tau+2P_{\rm out}\alpha\bigr).
\]

を証明する。ここで x は σ の実際の元の型への制限、Z は実際の合併正規化係数、H は `FeedbackIdealScores.idealScores`、Pout は実際に指定した全 block の raw output mass の和である。G=`payoffBound g M` は有限な \(\sum_{i,a}|g_i(a)|+\sum_c M_c\)。g、固定 feedback problem、M を固定した後、actuator の circuit/probe/label/内部質量パラメータ P やその精度を選ぶ前に定まる。型の数 N に一様な G は主張していない。原稿同様、N と feedback problem を固定した後の精度列に一様である。

証明の局所入力は (1) λ>0、(2) high/low が各 player で異なること、(3) M≥0、(4) literal binary encoding 2M(q−1/2)=w_a−w_ref、(5) 実際の weighted auxiliary raw mass≤τ、(6) 実際の各 component output law と target の共同 TV≤α、α,τ≥0 である。利得分子近似、最適反応、極限均衡は仮定していない。特に上式自体は σ の BNE 性を要しない。全 BNE に対する (6) は閉じた `FeedbackActuatorMergedInputs.exists_simultaneous_outputs` / `FeedbackActuatorSequence.exists_actual_sequence` から得られ、別モジュール `FeedbackRealization` がこの接続を担当する。(4) の target 選択も別の既証明選択結果へ渡す。したがって、この局所定理の宣言だけを無条件な主定理と読み替えない。

actual family 版は λ>0 の場合を扱う。原稿1461行の κ=λ=0で good block を省略する境界構成はこの定理の主張ではない。主定理への利用では正の κ と λ が選ばれる。汎用の状態分解・利得表・TV 補助結果そのものはこの正値制約に依存しない。

## 実際の定義と原稿対応

| 原稿 | Lean の実証内容 |
|---|---|
| 1452,1487–1492 | `payoffTable` は good original type に全状態・全 action profile で g を割り当てる。`actual_good_normal` は実際の `Elaboration.IsNormal` を証明。|
| 1469–1476 | bad type は自分の output block 以外で0。その block で専用の nonreference action のみ 2M(1_high−1/2)、他の own action は0。`badBlockPayoff_abs_le` は絶対値≤M。参照行動は全 own block で0。|
| 1454–1458 | 元の全状態の actual prior による分子を `ActualBaseNumerator.baseNumerator_actual_restriction` で P_i(t) G_i q_i(t,x) と同定。実際の output label 和を actual output law の期待値へ変換し、その raw target 和を `scaled_ideal_eq_raw` で同定。|
| 1461 | 共同 TV から任意の bounded payoff の期待値誤差≤2G TV を有限和で証明。good residual はその全状態質量×G以下。|
| 1469 | bad original-state numerator と bad residual numerator は有限和の各項が0なので正確に0。|
| 1476,1496–1501 | sibling の `rawIdealOutput_with_original_eq_idealScores` と接続し、good/bad の両方で同じ実際の H に対する一様誤差を得る。|
| 1478–1485 | component residual は original image と output image の補集合の実際の prior 和。合併残余は component 残余の mixture、Z倍すると weighted raw auxiliary mass の和となる。|
| 1503 | 今回の評価は全戦略に成立し、したがって全 BNE と全 helper indifference にも成立する。実際の BNE→全 component BNE は既証明 `FiniteComponentMerge.every_bne_restricts` を利用する。支持と極限の議論自体は後段の completion モジュールの責任。|
| 1535–1545 | target と actual output law は全相手共同 profile 上の分布。label を共有した有限混合をそのまま保ち、target が積分布であるという仮定を置いていない。|

## 正規化・全状態の扱い

raw component weight θ_k>0, Σθ_k=1、component normalizer W_k、Z=Σθ_k W_k を用い、正規化済み component prior の mixture weight は q_k=θ_k W_k/Z。component の raw output mass を varpi_k/θ_k に選ぶので、合併の実際の output mass は varpi_k/Z、元の全 profile の prior は p/Z であり、基準 prior は一度だけ保持される。

`sum_partition` は実際の合併状態空間を元の状態、全 output labels、それ以外の全残余に分ける。output の単射性と少なくとも一つの private helper 座標を使って重なりがないことを証明する。元の状態の component 間衝突は prior の和で処理される。残余を probe 等の名前で選別して取りこぼす方法ではない。

`originalPayoff` の自由な表は shared original types にだけ作用し、helper の payoff を変更しない。したがって components の original payoff が0であることと実際の helper 分子の正の共通倍率から、同じ merged BNE が全 component BNE に制限される。good type の厳密正常性と bad type の指定 incentive は両立している。

## ファイルと検証

汎用9モジュールは `FeedbackMergedOutputStates`, `FeedbackMergedPayoff`, `FeedbackMergedNumerators`, `FeedbackOutputLaw`, `FeedbackMergedOutputError`, `FeedbackMergedResidualMass`, `FeedbackMergedOriginalNumerator`, `FeedbackMergedUniformError`, `FeedbackMergedRawScores`。53定理、および実際の `originalPayoff` と `FeedbackOutputLaw.law` の定義を再帰的に公理検査した。

実 family 接続の `FeedbackActuatorNumerators` は12定理と4定義。これら16宣言の再帰的公理検査も終了。両検査を合わせた71宣言はすべて `propext`, `Classical.choice`, `Quot.sound` の範囲で、追加公理はない。対象ソースの `sorry` / `admit` / `axiom` 検索も該当なし。

- 汎用最終 build: `logs/feedback-merged-raw-scores-build4.log`、exit 0。
- actual 最終 build: `logs/feedback-actuator-numerators-build5.log`、7508 jobs、exit 0。
- 汎用公理検査: `scripts/feedback_merged_payoff_audit.lean` → `logs/feedback-merged-payoff-axioms.log`、55宣言、exit 0。
- actual 公理検査: `scripts/feedback_actuator_numerators_audit.lean` → `logs/feedback-actuator-numerators-axioms.log`、16宣言、exit 0。

数学的誤りはこの対象箇所では発見していない。原稿の有限多 block 合成と O(α)+O(τ) の記述を、正規化係数を含む実際の有限和の恒等式・不等式へ展開した補完である。一様誤差の最終定数 G と Pout は原稿の各型別定数より粗いが、固定 feedback problem のもとで有限かつ精度列に独立なので、要求される全均衡一様収束を保つ。実装上は Finset の列挙や Decidable instance の相違に伴う型同一視を明示的な和の合同・条件式同定で処理し、数学的仮定を追加していない。
