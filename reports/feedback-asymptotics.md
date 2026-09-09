# 固定解析パラメータでの直径消滅と N の選択

更新: この文書の局所定理は型に解析条件を明示した条件付き定理である。
現在は `KM.Analysis.ParabolicTransport.smooth_payoff_feedback_concentration` が、
固定した smooth compact cutoff と正の ν・η について、実際の大域 classical 解を構成し、
その解析入力を全て供給している。新しい接続と適用範囲は
`reports/parabolic-transport.md` を参照。有限実装・BNE limit の入力は依然として別工程。


`KM/FeedbackAsymptotics.lean`、namespace `KM.ConditionalComparison`。
基準は読み取り専用 `260908main5.tex`、693–700、737–747、752–754、780–787 行。

`actual_feedback_law_asymptotics` は、`N` を仮定側のパラメータから除いている。
`v,v_t,V,ν,η,β` と全ての正則性定数を固定し、`β>0` の下で

\[
\sup_{x\in F_N}\|\mu_{N,x}-\bar\mu_N\|_{TV}\longrightarrow0,
\qquad
\sup_{x,y\in F_N}\|\mu_{N,x}-\mu_{N,y}\|_{TV}\longrightarrow0
\]

を Lean の `Tendsto ... atTop (𝓝 0)` として証明する。
`F_N` は実際の feedback problem の全均衡であり、集合や prior 自体は N ごとに変わる。
supremum を固定候補や特定の均衡列に縮めていない。

実装した収束の段階は以下の通り。

1. 実際の数列 `1/N` と `(1/N)^γ` のゼロ収束を、`γ>0` の下で証明。
2. 任意の固定 `C₀` について、十分大きい N は正で `hC₀≤1/2` を満たす。
3. 証明済みの全均衡 TV rate `C_TV h^{β/2}` と非負性から squeeze theorem を適用。

正の N では `feedbackRadius`、`feedbackDiameter` は前ファイルの実際の `sSup`。
`N=0` だけを 0 に定義し、自然数全体上の数列として表現した。
この単一の初項は極限や N の存在定理に使う正の情報構造を変更しない。

最終の `exists_noise_size_for_completion` は、任意の `ρ>0` と任意の追加下限 `Nmin`
から、次の全てを満たす同じ N を返す。

- `N≥Nmin`、`N>0`、比較の small-step 条件。
- `canonicalLaw N ν η v` の確率性と、actual feedback equilibrium の非空性。
- **実際の半径 supremum 自体が** `ρ/8` 未満。
- 全 actual feedback equilibrium `x` で
  `tv (outcomeLaw hN x) (canonicalLaw N ν η v) < ρ/8`。
- 全均衡対の actual diameter supremum が `ρ` 未満。

ここで厳密 supremum bound は収束から得る。各点の厳密不等式を根拠なく supremum の
厳密不等式に置き換えることはしていない。
返される canonical center と全均衡についての `<ρ/8` は、そのまま
`KM.ActualCompletion.actual_time_agent_completion` の `center` と `hfeedback` の入力に合う。
従って `s,η`、次に `ν` と PDE のデータを固定し、その後 N を選ぶという原稿の順序を保つ。
good-type mass `nLν√d/s` のパラメータ選択をこの解析 rate に混ぜていない。

最終二定理では、rate、制御比較、supremum 上界、N の存在、収束は仮定ではない。
入力として残るのは明示した actual PDE、terminal 一致、全空間/全時間の
微分・Hölder 正則性とその定数、`ν≥0,η>0,0<β≤1` 等の数値条件。
PDE 解そのものの構成は別工程であり、本成果で主定理の完成を主張しない。
ActualCompletion に残る finite realization、全 BNE 部分列極限が feedback equilibrium
となる性質、追加質量・normality・decomposition も本ファイルでは供給しない。

一般の任意 filtered probability space に関する原稿の比較補題の全範囲ではなく、
実際の固定有限 fair-bit 情報構造と全 actual feedback equilibria に必要な条件付き版を閉じた。
数学的誤りを修正した箇所はなく、有限和・正の全 path mass・explicit TV 定数を用いて
原稿で省略された接続を実証している。

検証: `logs/feedback-asymptotics-build.log`、`scripts/feedback_asymptotics_audit.lean`、
`logs/feedback-asymptotics-axioms.log`。
ビルドは exit 0。全 10 定理の再帰的公理監査は標準の
`propext`、`Classical.choice`、`Quot.sound` の部分集合のみで、追加公理はない。
