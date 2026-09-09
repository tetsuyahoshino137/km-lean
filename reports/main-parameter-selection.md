# 主定理のパラメータ選択

原稿769–787、926–947行。`KM.MainParameterSelection.choose_main_parameters` は、先に得たsmooth compact cutoff V、幾何定数κ₀>0,C≥0、およびLを固定して、任意ε,ρ>0からs,η、ν、Nと中心分布を選ぶ。

- mは実際の有限行動数の最大値 `maxActionCard I A = Finset.univ.sup (fun i => card A_i)`。別の緩い上界へ置き換えていない。
- K=1+n(m−1)、D=2nC、εstar=nLν√d/s をそのまま使う。
- まずs,η>0とs+2η<κ₀、D(s+2η)<min(ε/4,ρ/16)。
- 次にν>0とKεstar<min(ε/4,ρ/16)。
- 固定したV,ν,ηの実PDEと全feedback集中定理を適用してNを選ぶ。そのNの全feedback均衡の分布が、同じ確率中心分布からρ/8未満になる。feedback均衡集合の非空性も返す。

実装精度やhelper型の選択は一切入力にも中間選択にも現れない。V,κ₀,C,Lは既に `generic_fixed_extension_ideal_scores` が元のg∉Zから構成する量であり、PDE解・正則性・直径を仮定として渡していない。このモジュール自身の入力はそのcutoffデータなので、単独で主定理とは呼ばない。

実行：`lake build KM.MainParameterSelection`、build2 exit 0（7459 jobs）。`logs/main-parameter-selection-build2.log` に保存。公理依存は標準三公理のみ。

独立意味監査により、供給元の幾何定数Cは原稿のmax_i C_iに代えて1+Σ_i C_iという正の共通上界を選ぶことを確認した。mの最大値、D=2nC等の式は厳密に維持される。Cの依存はg/行動次元だけであり、型数・prior・N・実装精度へは拡大していない。同じ存在結果に対する別の定数選択であり、原稿のliteral maxC_iを検証したとはしない。
