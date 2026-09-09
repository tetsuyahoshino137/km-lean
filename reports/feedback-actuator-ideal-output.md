# 実際のブロック添字と理想分子の一致

`KM/FeedbackActuatorIdealOutput.lean` は原稿 1454–1483 行、`eq:good_feedback_numerator` と悪い型の非基準行動ブロックの集計を対象とする。作成者による定式化確認であり、他担当による独立監査とは区別する。

`blockPayoff` は実際の有限状態表へ代入する関数を定義する。良いブロックでは 0、悪い型 \((i,t)\) の専用行動 \(b\ne a_i^0\) のブロックでは、受取人が \(b\) を選んだ場合だけ \(2M_{i,t}(\mathbf1_{\{\text{指定した相手の high}\}}-1/2)\)、他の場合は 0 である。指定相手は別の既存プレーヤーである。

`ownBlocks` はその型を受取人とするブロックだけを有限集合として選ぶ。良い型ではちょうど一つ、悪い型では非基準行動ごとにちょうど一つであることを `sum_good_blocks`、`sum_bad_blocks` で証明した。

各ブロックの共同 target は `FeedbackActuatorFamily.target` と同じ関数を使う。固定プレーヤーの共通型で有限和を書くため、他プレーヤーを受取人とするブロックに対する `targetAtPlayer` は 0 に延長する。そのようなブロックは `ownBlocks` の和に入らない。この便宜上の延長を確率分布だと主張していない。実際の受取人での target との厳密一致を別に証明した。

`rawIdealOutput` は、各担当ブロックの物理的出力質量と共同 target による利得期待値の積を実際のブロック添字上で合計する。`rawIdealOutput_good` はこれが \(\lambda P_i(t)G_i r_{i,t}\) に等しいこと、`rawIdealOutput_bad` は \(P_i(t)(w_i-w_{i,a_i^0})\) に等しいことを証明する。悪い型では、共同 high/low プロファイルの二点分布を有限和で積分し、\(2M(q_a-1/2)=w_a-w_{a_i^0}\) を使う。最後にすべての非基準行動を足し、基準行動についても値 0 を得る。\(\mathbb E[\prod_j]\) を \(\prod_j\mathbb E\) に変更する議論はない。

`rawIdealOutput_with_original_eq_idealScores` は、良い型の元状態の寄与 \(P_i(t)G_iq_i\) を加えると、全型・全行動について実際の `FeedbackIdealScores.idealScores` に一致することを証明する。入力する二値 target の厳密式は明示されており、これは前段の `generic_fixed_extension_ideal_scores` が構成したものを渡す。

このモジュールは理想期待値の有限和の厳密計算である。実際の BNE における出力誤差、共通正規化による分子の変換、残余状態の質量を使った近似評価は他モジュールと結線する工程として区別する。原稿の変更・数学的修正はない。

最終追加版の `logs/feedback-actuator-ideal-output-build6.log` は `lake build KM.FeedbackActuatorIdealOutput` の実行結果であり、exit 0、7498 jobs。良い型・悪い型の理想出力と最終 `idealScores` 同一視の推移的公理依存は `[propext, Classical.choice, Quot.sound]` のみ。

追加の `exists_original_payoff_bound` は固定した \(g,M\) から、元タイプに与える利得表だけに共通の有限上界を選ぶ。helper の利得はこの主張の対象外であり、原稿にない全 elaboration 族の一様利得上界を追加していない。`selected_physicalMass_good/bad` は各型の担当ブロック質量を、それぞれ \(\lambda P_i(t)\)、\((|A_i|-1)P_i(t)\) と厳密に計算する。


後続の実分子・残余質量・正規化への接続は `FeedbackActuatorNumerators.actual_numerator_error` により閉じ、`FeedbackRealization.exists_actual_feedback_realization` で全 BNE に一様な誤差列として統合した。後者の正式ビルドは `logs/feedback-realization-build2.log`、exit 0、宣言全文・主要依存先を含む別の公理検査は `logs/feedback-realization-audit.log`、exit 0。全依存は標準三公理のみ。
