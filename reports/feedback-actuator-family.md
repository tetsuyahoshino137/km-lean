# 全タイプのブロック族と一つのゲームへの合併

対象は原稿 `260908main5.tex` 1440–1503 行、Stage 2–5 のうち、有限ブロックの構成・原型の共有・全均衡での同時出力近似である。新規モジュールは `ProbeStrategyCoordinates`、`FeedbackActuatorFamily`、`FeedbackActuatorMergedInputs`。この記録は作成者による確認である。

`ProbeStrategyCoordinates` は回路の入力領域と、元の全プレーヤー・全タイプの混合戦略の積を、明示的な座標変換で結ぶ。双方向の逆写像、回路領域から通常の戦略空間への連続性、actual `originalType` における均衡制限との同一性を証明した。受取人自身の座標も含まれる。

`FeedbackActuatorFamily.Block` は「良い型」または「悪い型とその非基準行動の組」である。\(N>0\) から実際の date 0 型を選び、良い場合にはそのブロック、悪い場合には二つ以上ある行動から非基準行動を選ぶので、ブロック族の非空性は証明済みである。本文の主定理で使う \(\lambda>0\)、二人以上、各行動集合が二点以上という範囲を保つ。一般実装命題の \(\kappa=0\) 分岐はここでは対象外。

良いブロックの物理的出力質量は \(\lambda P_i(t)\)、悪いブロックでは \(P_i(t)\) である。良いブロックは任意の共同補正分布を目標とし、悪いブロックでは相手全員の high 成分からなる一つのプロファイルと、low 成分からなる一つのプロファイルの二点分布を目標とする。条件付き独立な目標に変更していない。

正の一様な生の混合係数 \(\theta_k=1/|\mathrm{Block}|\) を採用し、成分ゲームには \(\varpi_k/\theta_k\) の出力質量を要求する。各成分の利得は全元タイプについて 0 として、実際の `QuantileActuator.exists_uniform_actuator` を適用した。補助ホストは別の既存プレーヤーであり、戦略的プレーヤーは増えない。各成分の内部質量を \(\tau\) 未満にすると、合併後の生の内部質量 \(\sum_k\theta_k\mathrm{aux}_k<\tau\) が従う。これは全 elaboration に共通の利得上界を追加するものではない。

`Parameters` に格納するものは有限回路、probe 数、label 数、正の内部質量だけである。均衡・近似・正常性・実装可能性といった数学的な主張はフィールドへ移していない。`exists_component_family` がこれらのパラメータを実際に選び、全成分の全 BNE における近似を結論として証明する。

`sum_physicalMass` は、全ブロックの物理的質量の有限和が厳密に

\[
\sum_i\left[\lambda\sum_{t\in S}P_i(t)
 +( |A_i|-1)\sum_{t\notin S}P_i(t)\right]
\]

であることを証明し、原稿の Stage 4 の `RealizationMassAccounting.outputMass` へ接続する。

合併では元タイプを共有し、各成分の helper は成分番号で識別する。成分の全生質量を \(W_k\) とすると、実際の混合確率は \(\theta_kW_k/Z\) であり、\(Z=\sum_k\theta_kW_k\)。`merged_original_prior` は元状態の確率が正確に \(P(t)/Z\) であることを証明する。\(Z=1+\sum_k\theta_k\mathrm{aux}_k+\sum_k\varpi_k>0\) も厳密等式である。

`output_original_iff` は各 output label に現れる元タイプが、ちょうどそのブロックの受取人であることを証明する。他の全プレーヤーの output 型は fresh であり、元型の埋め込みの像に入らない。output label の単射性と private helper の存在も実証している。

`exists_simultaneous_outputs` の量化は

\[
\exists\text{有限成分族 }P,\quad
\forall\text{ 元タイプの利得表 }u,\quad
\forall\sigma\in\operatorname{BNE}(E(P,u)),\quad
\forall k,\quad
\operatorname{TV}(\text{output}_k(\sigma),\text{target}_k(\sigma|_T))<\alpha.
\]

全成分で同じ一つの均衡 \(\sigma\) と同じ元戦略制限を使用する。各成分の元利得が 0 であるため、合併後に元タイプの利得表を任意に指定しても、その BNE の成分への制限は各成分ゲームの BNE になる。これを actual payoff/marginal の恒等式から証明済みの合併定理に適用している。helper の同順位での任意混合も除外していない。合併ゲームの有限性と BNE の存在も証明済みであり、空均衡による近似ではない。

現時点で正常な元タイプに実際の \(g_i\) を割り当て、悪い型に専用出力利得を割り当てた最終利得表の分子を `idealScores` に結ぶ工程は別である。今回の定理は任意の元利得表に対応するため、その後の利得表選択を妨げないが、その分子一致を完了したと主張しない。

実行記録：`ProbeStrategyCoordinates` build2 は exit 0、7409 jobs。`FeedbackActuatorFamily` の全宣言と質量等式は `logs/feedback-actuator-merged-build3.log` の family 部分で成功。`FeedbackActuatorMergedInputs` の確定ログは `logs/feedback-actuator-merged-build5.log`、exit 0、7492 jobs。主要宣言の推移的公理依存はすべて `[propext, Classical.choice, Quot.sound]` のみ。原稿の修正はない。有限集合の添字順・同値な Fintype 実装の照合を明示した。


最終追加監査 `lake env lean checks/FeedbackActuatorFamily.lean` は exit 0、ログ `logs/feedback-actuator-family-audit.log`。Parameters の数値・回路フィールドと主要宣言型を再出力し、公理検査を実行した。後続の実際の利得分子への接続は `FeedbackActuatorNumerators.actual_numerator_error`、実装列は `FeedbackRealization.exists_actual_feedback_realization` で完了した（各主定理必要範囲の制限は `reports/feedback-realization.md` 参照）。
