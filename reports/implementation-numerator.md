# 実装の利得分子と極限の接続

対象は唯一の基準原稿 `260908main5.tex` の1456–1459、1461–1477、1494–1503行。

`FeedbackImplementation.originalRestriction` は、Eの実際の混合戦略σと元タイプの写像ιから、元の全player/type行動確率を取り出す。ιを具体構成のcanonical inclusionに一致させることは適用時の義務である。

`bne_scaled_numerator_support` は、実BNEのinterimPayoff条件を、実正周辺を用いて未正規化numerator条件へ移す。正scaleを掛けても支持上の弱い最大化を保つ。`every_bne_subsequence_limit` は全l・全BNEに共通する誤差err_l→0、連続なideal score H、Hとfeedback wの厳密な最大化集合同値を入力として、任意BNE選択列・任意StrictMono部分列・任意極限のsupportMaxを証明する。近似は任意helper混合に対して要求され、均衡を選んで近似する仮定ではない。

`actual_time_agent_limits_of_uniform_numerators` はこれをactual TimeAgentFeedbackのStrategy/feedbackへ適用し、`actual_time_agent_completion` のhlimitと同じ量化の結論を返す。happrox、hH、hmaxを具体構成から充足する仕事は残っており、これらの含意を実装命題の完成とは報告しない。独立照合は `implementation-limit-audit.md`。

成功ログ: `feedback-implementation-limit-build2.log`（7363jobs）、`actual-implementation-limit-build2.log`（7371jobs）。標準3公理のみ。第15回統合監査にも含む。

`PayoffApproximation.weighted_payoff_difference_le_tv` は、full joint opponent lawのTV変動からraw output mass weightを掛けた利得誤差≤2 weight M αを証明する。`BadTypeTargets.exists_bad_type_targets` は固定コンパクト戦略空間上の連続wから、1+|w_a−w_ref|<Mとq_a∈(0,1)、2M(q_a−1/2)=w_a−w_refを構成する。これらは有限ゲームそのものではなく、構成へ渡す確率・利得計算である。成功は`bad-type-blocks-build2.log`中の当該dependency jobsで確認できる（同ログ全体は次の別lemmaの型エラーにより失敗、全体成功とはしない）。

## 悪い型の二点分布と質量の会計

`KM.BadTypeBlocks` の build3 は exit 0。全相手行動プロファイル上の二点分布、確率の正当性、連続性、二点の読み出しによる期待利得 `2M(q−1/2)`、基準以外の全行動ブロックを足した `P(w_a−w_ref)` を検証した。依存する `BadTypeTargets` と `PayoffApproximation` も検証済み。公理依存は標準三公理のみ。

`KM.RealizationMassAccounting` の build4 は exit 0。原稿1475–1491、926–934行に対応する。有限の相関共通事前分布における周辺確率の総和と集合への和、good type と bad type の出力質量和、および `Dκ+(K−1)εstar` の上界を証明した。`actual_noise_outputMass_bound` は実際の prefix prior と good sets を使い、その確率上界を仮定していない。`normal_mass_KD` は追加質量による正常率の損失を示し、追加質量0も含む。これは実装された block family の質量和と一致させるための会計補題であり、有限 elaboration 全体の実装命題を単独で証明したものではない。

## 構成から渡す入力を絞った仕上げ

`KM.actual_time_agent_completion_from_uniform_numerators` を `ActualNumeratorCompletion.lean` に実装し、build1 exit 0（7383 jobs）、標準三公理依存を確認した。actual finite E_l とそのoriginal inclusionについて、元prior保持式、good typesの全state正常性、added mass上界、全BNEに一様な raw numerator近似を入力する。残余χと全outcome式、正常率の損失、任意BNE列の全部分列極限、固定Nのコンパクト性、BNE非空、同じE_lのdiameter≤7ρ/8<ρはその入力から証明される。

この宣言には happrox が明示的に残る。Hの連続性・BR同値とfeedback集中は既に別の無条件構成が供給できるが、実際の合併利得表に対する happrox の実証が済むまでは、これを原稿主定理の検証完了とはしない。
