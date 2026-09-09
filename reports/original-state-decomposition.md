# 実際の全状態分布と正常率

原稿 `eq:full_outcome_decomposition`（830–842行）、Stage 4（1481–1491行）への橋。

`KM.OriginalStateDecomposition` は任意の実有限 elaboration E と元タイプの単射埋め込み ι に対し、実共通事前分布が埋め込まれた元状態で p(t)/(1+Λ) と一致することから、元状態の像の補集合を明示的に取る。残余 χ は、その補集合上の実状態確率と実戦略の行動積を合計し、1+Λ倍したものである。χ≥0、Σχ=Λ、実際の全outcomeが `(originalLaw+χ)/(1+Λ)` であることと TV≤Λ/(1+Λ) を証明した。Λ=0を排除せず、BNE条件すら要しない恒等式である。

元のgood typeがEの全正確率状態・全行動で正常であることから、Eの全員正常イベント確率が p(allGood)/(1+Λ) 以上になることも証明した。ここで正常性は元状態だけに制限していない。

`KM.ActualStateDecomposition` では p を実際の有限noise prior、元戦略を `FeedbackImplementation.originalRestriction` とし、originalLawが time-agent outcomeLaw と一致することを証明した。actual good sets の既証明の確率評価を使い、正常率≥1−εstar−Λまで導いた。

検証: `lake build KM.ActualStateDecomposition`、`logs/actual-state-decomposition-build3.log`、exit 0（7374 jobs）。全関連依存が同ビルドを通過し、主要宣言の推移的公理依存は propext / Classical.choice / Quot.sound のみ。先行する開発ログに失敗を残しているが、成功として扱うのはこの記録である。第16回統合開始後の追加のため、第16回の対象には含まれない。

本結果は構成ゲームの元状態prior式・単射性・good normalityを使う接続定理であり、それらを独自公理とした主定理ではない。実構成からその入力を供給する工程と区別する。

## 元状態の利得分子

`ActualOriginalNumerator` build5 exit 0（7409jobs）、`ActualBaseNumerator` build1 exit 0（7440jobs）で、actual priorの元状態分子が正のtype marginal × actual correlated opponentBeliefで評価したgに等しいことを証明した。前者の `rawOriginalNumerator_eq` と後者の `baseNumerator_actual_restriction` は全opponent積を共通priorの期待値内に保ち、受取人の候補行動を比較するときの評価ベクトルは固定する。BNE条件は不要。主要declはいずれも標準三公理のみ。第17回統合の開始後の追加なので、成功記録は上記個別ログで区別する。
