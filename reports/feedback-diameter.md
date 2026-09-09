# 実際の全行動分布の TV 半径と直径

更新: この文書の局所定理は型に解析条件を明示した条件付き定理である。
現在は `KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration` が、
固定した smooth compact cutoff と正の ν・η について、実際の大域 classical 解を構成し、
その解析入力を全て供給している。新しい接続と適用範囲は
`reports/parabolic-transport.md` を参照。有限実装・BNE limit の入力は依然として別工程。


`KM/FeedbackDiameter.lean`、namespace `KM.ConditionalComparison`。
唯一の基準は読み取り専用 `260908main5.tex`、693–700、737–747、752–754 行。

`canonicalLaw N ν η v` を、実際の `pathPrior N`、各プレイヤーの独立な一様日付、
その日付の `canonicalForward` から得る行動確率によって定義した。
候補戦略 `x` はこの定義の引数に存在しない。`canonicalLaw_probability` は `N>0` で
確率分布であることを証明し、`canonicalLaw_full_date_formula` は実際の全日付標本式

\[
\bar\mu_N(a)=\sum_\omega P_N^{noise}(\omega)
\sum_{(k_i)_i}\prod_i\frac1N\widehat s_{i,k_i}(\omega)(a_i)
\]

を証明する。共通の noise path の期待値は、常に全プレイヤーの積の外側にある。
`outcomeLaw_eq_sharedPathDateLaw` は、既存の共通型 prior による actual `outcomeLaw`
が同じ shared-path/date 標本式に等しいことを全 joint-action 座標で証明する。

各プレイヤーの simplex 条件は実際の戦略の定義または
`feedbackDrift_simplexes` から供給する。ProductTV の実証済み hybrid argument と
有限非負混合の TV 凸性を用い、全経路・全日付で full Euclidean control error が
`r` 以下なら

\[
\|\mu_{N,x}-\bar\mu_N\|_{TV}\le\frac d2r,
\qquad d=\sum_i|A_i|
\]

を `outcomeLaw_tv_le_of_control_bound` で証明する。
座標差は Euclidean norm 以下であり、各 block の `|A_i|/2` を実際に足し合わせた。
未証明の norm equivalence 定数や二人限定の係数は用いない。

`feedbackRadiusAt` は**全**フィードバック均衡を subtype として量化した半径の `sSup`、
`feedbackDiameterAt` はその全均衡対の `sSup` である。
有限 feedback equilibrium の存在から集合の非空性を供給する。
確率分布の TV が 1 以下であることから有界性も証明し、supremum の非負性と
各均衡の距離が supremum 以下になることを確認する。
`feedbackLaw_bounds_from_control` は上の単一均衡評価と三角不等式から
全半径 supremum `≤dr/2`、全直径 supremum `≤dr` を実証する。
単に「各対で `<c`」を仮定して supremum を `<c` としてはいない。

最終 `actual_feedback_law_diameter_bound` では、制御差の仮定は残らない。
`actual_feedback_full_comparison` を実際に適用し、PDE と actual derivative regularity
だけを明示入力として、定数

\[
C_{TV}=d(1+C_0e^{C_0})L_f e^{2C_0}C,
\quad C_0=LL_f,\quad L_f=\frac1{2\eta}
\]

について、各 actual outcome と canonical law の距離および全半径 `≤(C_TV/2)h^{β/2}`、
全直径 `≤C_TV h^{β/2}` を得る。ここで `C` は `FeedbackComparison.consistencyBound`
で `B=√|I|,d=Σ_i|A_i|` とした定数。
`C_TV` に `N`、候補均衡、prefix、位置、経路は含まれない。
PDE の勾配上界 `L` を、good-type mass に現れる payoff extension の Lipschitz 定数と
同一視していない。`nLν√d/s` や good-type 事象は本証明の入力ではない。

PDE・終端一致・global C²・微分有界性・空間/時間 Hölder 条件は型に全て列挙され、
`reports/feedback-comparison.md` と同じ内容で未構成のまま明示する。
原稿の一般 filtered-space comparison 全体や、任意の抽象 exact-solution 族への
無条件定理を完成したという主張ではない。ここで閉じた対象は主結果に必要な
固定有限 fair-bit tree 上の**全 actual feedback equilibrium**。

検証: `logs/feedback-diameter-build.log`、`scripts/feedback_diameter_audit.lean`、
`logs/feedback-diameter-axioms.log`。
ビルドは exit 0。全 16 定理の再帰的公理監査は標準の
`propext`、`Classical.choice`、`Quot.sound` の部分集合のみで、追加公理はない。
