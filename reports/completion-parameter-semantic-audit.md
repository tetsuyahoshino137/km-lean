# 完成用補題・実状態分解・パラメータ選択の意味監査

現行 `260908main5.tex` の Section 5（769–852 行）と多人数の定数・完成（926–962 行）を、`ActualNumeratorCompletion`, `ActualStateDecomposition`, `OriginalStateDecomposition`, `MainParameterSelection` の現行定義・最終宣言に照らして確認した。必要な依存先 `ActualImplementationLimit`, `FeedbackImplementationLimit`, `Compactness`, `FiniteConstruction`, `Completion`, `Parameters`, `GoodTypes`, `TotalVariation`, `Corollary` も読み戻した。原稿と参照資料は変更していない。

## 判定と明示的な未充足入力

監査範囲では数学的な不整合を見つけなかった。全均衡列から固定 N における全 BNE 一様性を導く論理、追加状態を全部含む実 outcome 分解、追加質量ゼロの場合、実 `sSup` の評価、同じ有限 elaboration の選択、正パラメータの順序はいずれも保持される。

`actual_time_agent_completion_from_uniform_numerators` は条件付き中間定理である。特に以下を実構成から供給することが前提であり、この宣言自身が証明したとはいえない。

- 実ゲーム列 E と original embedding、その単射性、retained prior、good 型の exact normality、追加質量の上界。
- 連続な ideal score H と feedback の最大化集合の全 ties を含む一致。
- `herr : err_l → 0` と、全段階・全 BNE・全 original type/action に対する実 raw numerator の一様近似 `happrox`。
- 固定 N の全 feedback equilibrium が指定 center から ρ/8 未満にあること。

これらは名前付きの明示的な引数であり、型classや不透明な structure の証明フィールドへ隠していない。パラメータ選択は最後の feedback 集中を別途実証し、実現構成は残る numerator 等を供給する工程である。この監査だけから最終主定理を無条件に完成したとみなさない。

## 全 BNE 列と固定 N の一様性

`ActualImplementationLimit.actual_time_agent_limits_of_uniform_numerators` は、実 E_l の任意の全添字 BNE 列 σ_l、任意の狭義増加部分列 φ、元戦略の任意の極限 x を量化する。正の scale を掛けた分子の近似と H の連続性から、その同じ部分列の分子が H(x) へ収束する。極限で確率が正の action は十分後でも正確率なので、実 BNE の弱い最適反応不等式を極限へ渡せる (`BestResponseLimit.support_max_preserved_in_limit`)。`hmax` を使い feedback の support 条件へ戻す。唯一の均衡や一つの都合のよい部分列に限定していない。

`FiniteConstruction.bneRestrictions` は各 E_l の**全**実 BNE の元戦略への像である。実ゲームの型集合は l とともに変わってよいが、元戦略空間は固定 N の有限個の action simplexes の積である。`ActualCompletion` はこの実空間のコンパクト性と、実 outcomeLaw の連続性・確率性を供給する。

`selectionLimitProperty_of_bne_sequence_limits` は全添字の restriction の選択から、各添字でそれを実現する実 BNE を取り出す。次に `Compactness.eventually_all_mem_of_selection_limits` は、一様性が失敗するなら増加する不良添字を取り出し、`extend_subsequence_selection` で抜けた全添字に非空の BNE restriction を補充する。部分列の選択を全添字の選択と同じものだと省略していない。コンパクト性による収束部分列の極限は hlimit により feedback 集合に入り、一方で開近傍の閉補集合にも入るため矛盾する。

これは原稿 801 行の補充をそのまま論理的に実装する。補充に必要な各 E_l の BNE 非空性は有限ゲームの存在定理で証明済みであり、空集合による空虚な全称ではない。この近傍論法そのものに feedback 集合が閉であるという仮定は不要である。極限がその集合に属することは hlimit から得るため、原稿の閉集合の説明を省いたことは欠落ではない。

`Completion.fixed_level_uniform_tv` は固定 center の ρ/4 未満の開集合を使う。全 feedback law が ρ/8 未満にあることから、その集合が全 feedback を含む。結論は「十分大きな全 l の全 BNE restriction」に対するもの。N と l の二重極限の交換はない。

## 実際の追加 outcome measure χ と Λ=0

`OriginalStateDecomposition.originalState` は original type の profile を実 E の profile に埋める関数である。各型の単射性から全 profile の単射性が証明される。

追加状態の raw weight は、original profile の像の補集合上で `(1+Λ)*E.prior(t)`、original の像上でゼロである。`residualOutcome` はこの重みと実 mixed actions の積を全状態で足した measure である。ここでの residual は「designated output 以外の内部状態」ではなく、**original 以外の全状態**を指す。output、probe、read、内部、dummy、その他すべてが χ に含まれる。

retained prior が `p(t)/(1+Λ)` で、original profile が単射であることから、全 prior の和1を使い追加 raw weight の総和が厳密に Λ と計算される。状態ごとの action product は確率分布なので、χ の各成分は非負、全 action での和も Λ。これらは任意の実戦略について成り立ち、BNE は不要。

`full_outcome_decomposition` は実 E の全状態和を分割し、全 action 座標について

\[
\mu_{E,\sigma}(a)=\frac{\mu_{\mathrm{original},\sigma}(a)+\chi_\sigma(a)}{1+\Lambda}
\]

を導く。`ActualStateDecomposition.actual_originalLaw_eq` は、この original law を実 finite time-agent prior と同じ restriction の `outcomeLaw` に一致させる。相手間や時間間の相関を失う積への置換はない。

`TotalVariation.addedOutcome_tv_le` は χ/Λ を一切定義せず、分母が常に正の `1+Λ` だけで

\[
\|\mu_{E,\sigma}-\mu_{\mathrm{original},\sigma}\|_{TV}
 \le \frac{\Lambda}{1+\Lambda}\le\Lambda
\]

を示す。したがって Λ=0 を除外しない。非負で総和0の χ はゼロになる補題もある。原稿 830–842 行の全事前分布に関する式を実 outcome の定義から証明している。

## Normality と同じ有限 elaboration

`actual_normality_mass_ge` は元の actual prior における allGood event の確率が `1-ε*` 以上であることを `GoodTypes.allGood_mass_ge` から得る。good type の normality 入力は、元状態だけでなく、その型を含む全正確率状態・全行動に対する `E.IsNormal g` である。

original の good event を実 E へ埋め、正規化後の normal probability は少なくとも `(1-ε*)/(1+Λ)`、さらに `1-ε*-Λ` 以上になる。追加上界 `Λ_l≤Dκ+(K−1)ε*+τ_l` と合わせ、異常確率は `Kε*+Dκ+τ_l` 以下となる。

`Completion.exists_implementation_index` は、全 restriction の一様性が成り立つ eventual set と、`τ_l<min(ε/4,ρ/16)` の eventual set の共通部分から一つの l を選ぶ。同じ E_l が全条件を満たす。原稿 817–827 行どおり、異常確率は `3ε/4<ε`、追加比率は `3ρ/16` 未満となる。

## sSup と 7ρ/8

各 BNE の full outcome は、同じ center から

\[
\rho/4+3\rho/16=7\rho/16
\]

未満である。三角不等式により、任意の二つの BNE outcome の距離は 7ρ/8 未満になる。

`Elaboration.outcomeDiameter` は `Corollary.lean` の実定義 `sSup E.outcomeDistances` であり、この集合は**全実 BNE の全組**からの距離を含む。実 BNE の存在から集合は非空。`FiniteConstruction.finite_construction_conditional` は `csSup_le` により上限そのものの `≤7ρ/8` を得てから、ρ>0 により `<ρ` を結論する。「全組が厳密に c 未満」から「上限が c 未満」を直接結論する誤りはない。原稿 850–852、957–960 行に対応する。

## 定数と選択順序

`MainParameterSelection.maxActionCard` は有限集合上の natural-number supremum であり、非空のプレーヤー集合に対し厳密に `m=max_i|A_i|`。各 action cardinal が m 以下であることも証明する。`Coordinate I A` は dependent pair `(i,a_i)` なので、その cardinal は `d=∑i|A_i|`。

`Parameters.lean` の定義は厳密に

\[
n=|I|,\quad K=1+n(m-1),\quad D=2nC,\quad
\varepsilon_*=\frac{nL\nu\sqrt d}{s}.
\]

二人用の K,D をそのまま人数によらず使うことや、次元 d を opponent profile 数に取り替えることはしていない。good mass の n は実 prior 上の有限 union bound に由来し、N に一様である。

一つの別選択を記録する。原稿 926 行は C を各 C_i の最大値と記すが、供給元 `GoodTypeCorrection.generic_uniform_constants`（45 行）は `C=1+∑i C_i` という正の共通上界を使う。literal な最大値との等式は検証していない。すべての correction に有効な共通上界であり、g と固定 action 次元だけに依存し、N、型数、prior、後続の実装精度には依存しない。対応する κ₀ を小さく選び `Cκ₀≤1/2` とする。D はこの C を使って厳密に 2nC。これは存在定数の有効な別選択であり、主定理の弱化や原稿の数学的誤りの修正ではない。

`choose_main_parameters` の順序は、固定 V,L,κ₀,C と ε,ρ、次に正の s,η、次に正の ν、最後に有限 N と canonical center である。s,η は `s+2η<κ₀` と `D(s+2η)<min(ε/4,ρ/16)` を満たす。s を固定してから ν を選び、`Kε*<min(ε/4,ρ/16)` とする。この後に実 PDE と全 feedback 集中を呼び、同じ V,ν,η に対する center と十分大きな N を選ぶ。実装精度 l はその選択に登場しない。

パラメータ選択定理は V の smooth compact 性を入力するが、PDE 解や regularity、feedback 集中を入力しない。それらは `smooth_payoff_feedback_concentration` で証明する。一方、L が V の Lipschitz 定数であること、V が元 payoff polynomial と一致すること、C が correction に有効であることは、この純粋な選択定理の入力・結論ではない。これらを使う後段へ同じデータを渡すのは `generic_fixed_extension_ideal_scores` からの最終合成の仕事である。別の V や L を混ぜてよいとする意味ではない。

## 実行確認と完了条件

`logs/completion-parameter-semantic-audit.log` に、部分列補充、一様性、実 χ の質量、Λ=0 を含む TV、actual normality、全 BNE 極限、条件付き完成、パラメータ選択の主要9宣言の再帰的公理出力を保存した。Lean 4.24.0 の実行は終了コード0で、全9宣言が `propext`, `Classical.choice`, `Quot.sound` のみを使用する。意味監査はそれとは別に上記の定義・証明から行った。

この監査対象は、必要な実入力を受け取れば同じ有限 E_l の全 BNE outcome の直径まで導く完成用補題である。`happrox` を含む実 realization の入力を供給し、V,L,C 等も同じ generic ideal score 構成から消去した最終宣言を確認するまでは、ここで主定理が無条件に閉じたとは報告しない。
