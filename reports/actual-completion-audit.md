# `actual_time_agent_completion` の数学的宣言監査

対象は `KM/ActualCompletion.lean` 14–57行（下記snapshot）と、唯一の数学的基準である読み取り専用原稿 `260908main5.tex` 793–852行。証明の依存先 `FiniteConstructionWithBNE.lean`、`FiniteConstruction.lean`、`Compactness.lean`、`Completion.lean`、`Corollary.lean` も確認した。

**判定:** この宣言は、実際に定義されたtime-agent戦略・feedback均衡集合・original action lawを使う、固定Nの **条件付きcompletion中間定理** である。`actual` はこれらの対象が抽象的な代理写像でなく実際の定義であることを示す。elaboration列の構成、realizationの極限性、PDE比較や主定理全体が完成したことを意味しない。

## 1. 通常の数学への書き戻し

有限I、各有限A_iについて |A_i|≥2 とする。N≥1を固定し、D=Σ_i A_i、

\[
\Sigma_N=\prod_{i\in I}\prod_{t_i\in T_N}\Delta(A_i),
\qquad T_N=\operatorname{PrefixType}(D,N)
\]

を実際のprefix戦略空間とする。固定写像Vと実数ν,ηにより、実装済みの式

\[
w_i(t_i,x)(a_i)=\mathbb E_{P_N^{\rm path}}
 [V(Z(x,\omega)+\nu W_N(\omega))(i,a_i)\mid t_i]
 -2\eta x_i(t_i)(a_i)
\]

を定義する。F_N⊆Σ_Nを、そのwに対して各型の正の確率を持つ行動が評価最大となる全feedback均衡集合とする。μ_N(x)は実際の固定prior P_Nから生成される全original action lawである。

gを基準ゲーム、E_lを各l∈ℕに対する同じプレイヤー・行動集合を持つelaborationとする。B_l=BNE(E_l)、r_l:(E_lの全戦略)→Σ_Nを与える。c∈ℝ^Aを共通center、χ_{l,σ}∈ℝ^Aを追加行動質量、Λ_l,τ_l∈ℝを与える。

ε,ρ>0、ε_*≥0とし、K,d_κ∈ℝが

\[
K\varepsilon_*<\varepsilon/4,\quad d_\kappa<\varepsilon/4,
\qquad
K\varepsilon_*<\rho/16,\quad d_\kappa<\rho/16
\]

を満たすとする。ここで **d_κはLeanの単一変数`Dκ`** を書き戻した記号であり、この宣言内ではD・κという2変数の積として定義されていない。

以下を仮定する。

1. τ_l→0であり、全E_lは有限。
2. **全選択列の極限性:** 任意の列σ_l∈B_l、任意の狭義増加φ:ℕ→ℕ、任意のx∈Σ_Nに対して
   \[
   r_{\phi(n)}(\sigma_{\phi(n)})\longrightarrow x
   \quad\Longrightarrow\quad x\in F_N.
   \]
3. **全feedback均衡の解析的radius:**
   \[
   \forall x\in F_N,\qquad
   \|\mu_N(x)-c\|_{\rm TV}<\rho/8.
   \]
4. 全lで、exact normalityを満たす型profileの実際のprior massが
   \[
   P_{E_l}(\forall i,\ t_i\text{ is normal relative to }g)
     \ge1-(K\varepsilon_*+d_\kappa+\tau_l)
   \]
   であり、Λ_l≤d_κ+(K−1)ε_*+τ_l。
5. 全lと全σ∈B_lでχ_{l,σ}(a)≥0、Σ_aχ_{l,σ}(a)=Λ_l、かつ実際の全outcomeが
   \[
   \mu_{E_l,\sigma}(a)
   =\frac{\mu_N(r_l\sigma)(a)+\chi_{l,\sigma}(a)}{1+\Lambda_l}
   \]
   を満たす。

**結論:** ある一つのlについて、E_lは有限ε-elaborationで、B_l≠∅、さらに

\[
\sup_{\sigma,\sigma'\in B_l}
\|\mu_{E_l,\sigma}-\mu_{E_l,\sigma'}\|_{\rm TV}
\le7\rho/8<\rho.
\]

Leanの`Elaboration.outcomeDiameter`はこの **全BNEの全組** の距離集合の`sSup`である。選択された一つの均衡や部分集合だけのdiameterではない。

## 2. 原稿793–852行との対応と証明の実体

| 原稿行 | 対応・証明状況 |
|---|---|
| 793 | Σ_Nのコンパクト性を実際のproduct simplexに対して構成済み定理から取得。有限次元位相の第一可算性もinstanceから得る。 |
| 793–798 | 原稿はF_Nの閉性も説明する。本completion証明はF_Nの閉性を使用せず、開近傍Uの補集合の閉性を使う。従って閉性の未証明仮定を隠しているのではなく、必要条件を弱めた証明である。 |
| 799 | 全有限E_lのBNE存在は`bne_exists_of_paper_actions (hfinite l) hA`から実証し、存在仮定`hne`を除去した。F_Nの非空性はコンパクト性+hlimitからも導けるが、最終宣言の結論には個別に追加していない。 |
| 801 | `selectionLimitProperty_of_bne_sequence_limits`はhlimitのactual BNE列から集合値条件を導く。`eventually_all_mem_of_selection_limits`は悪い狭義部分列を取り、`extend_subsequence_selection`で選ばなかった全指数を有効なBNE restrictionで埋める。有限BNE存在がこの補充を正当化する。 |
| 803–811 | μ_Nの確率性・連続性を`TimeAgentFeedback.outcomeLaw_probability/continuous`で満たす。`fixed_level_uniform_tv`から、あるl₀以後の全l・全σ∈B_lでTV(μ_N(r_lσ),c)<ρ/4を得る。Nは固定したままであり、Nとlの極限交換はない。 |
| 817–819 | eventualな全均衡一様性とτ_l→0を同時に満たす一つのlを選ぶ。τ_l<min(ε/4,ρ/16)。 |
| 821–828 | hnormalと数値budgetからε-elaboration性を導き、haddedBoundとε_*≥0からΛ_l<3ρ/16を導く。normality boundとadded boundそのものはrealization側の仮定。 |
| 830–837 | 実際のoutcomeMassについてhdecompositionを使用。χの非負性・総質量も入力。actual E_lの状態partitionからこれらを作る適用はまだこの定理内で行われない。 |
| 838–843 | 選んだlの一つのBNEとhχmass/nonnegからΛ_l≥0を導く。`addedOutcome_tv_le`系によりTV(full,original)≤Λ_l/(1+Λ_l)≤Λ_l。Λ_l=0も同じ証明で含み、χ/Λ_lによる未定義な除算に頼らない。 |
| 844–847 | original radius<ρ/4と追加質量<3ρ/16を三角不等式で合わせ、**全BNE**のfull radius<7ρ/16。 |
| 848–852 | 任意の2均衡の距離を共通center経由で評価し、`csSup_le`でsup≤7ρ/8とする。その後ρ>0から7ρ/8<ρ。各組の厳密不等式をそのままsupの厳密不等式へ置き換える誤りはない。 |

## 3. 宣言に残る入力の全分類

| 宣言名 | 意味と、まだ何を示す必要があるか |
|---|---|
| `N`, `hN` | 固定された正の解像度。必要な解析的radiusを満たすNを選ぶ仕事は`hfeedback`に残る。 |
| `V`, `ν`, `η`, `g` | この定理内ではVとgのcutoff一致、ν≥0、η>0、固定データ選択順序を仮定も構成もしていない。単なる条件付きcompletionには不要。原稿全体へ適用する際は`TimeAgentPayoff.exists_fixed_extension_all_finite_problems`等の構成と同一のデータに結び付ける必要がある。 |
| `E` | 列E_lの存在自体を受け取る。指定されたg/V/N等に対するrealization列をこの定理が構成するわけではない。Elaboration構造のprior・正周辺・内部payoff boundなどはE_lのデータとして既に満たされている必要がある。 |
| `restrict` | 全elaboration戦略から実際のΣ_Nへの写像。original typeの埋め込みからの字義通りのrestrictionを構成したことは、この型だけからは従わない。適用時にrealizationのrestrictionへ同定する。 |
| `center` | 任意のℝ^Aのベクトル。確率分布、feedback均衡からのlaw、原稿のμ̄_Nであることは仮定していない。三角不等式は任意centerでも成立するので補題として正しいが、原稿のcenter選択は別仕事。 |
| `χ`, `Λ`, `τ` | 任意の列/写像として入力。追加状態からのχ、追加状態の総非正規化質量Λ、realization精度に応じたτを具体的に構成する必要がある。 |
| `ε`, `ρ`, `hε`, `hρ` | 求める正の精度。主定理への適用では任意のε,ρへの応答が必要。 |
| `K`, `εstar`, `Dκ`, `hstar` | 自由な実数とε_*≥0。K=1+n(m−1)、ε_*=nLν√d/s、Dκ=(2nC)κ等の式は宣言内にない。GoodTypesの実証済み確率評価と、補正幾何・realizationの係数への同定が残る。 |
| `hKε`, `hDε`, `hKρ`, `hDρ` | 4つの数値budget。選択可能性・正しい順番でν,η,s等を選ぶことはここでは証明しない。既存数値補題を実際の定数へ適用して満たす必要がある。 |
| `hτ` | τ_l→0。realization列からこの残差を得る証明が必要。非負性はこのcompletionに必要なく、原稿より一般化されている。 |
| `hfinite` | 全E_lが有限。仮定として残る。**有限ならBNEが存在する** 部分だけが既に除去された存在義務。 |
| `hA` | 各|A_i|≥2という原稿の行動仮説。このcompletion内ではBNE存在のための非空性にも使う。 |
| `hlimit` | 全actual BNE選択列の全strict部分列極限がactual feedback均衡になる命題(c)。realizationの中心的な未接続仮定。単一選択列、一部のBNE、Markov均衡だけの性質で代用できない。 |
| `hfeedback` | 固定Nにおける全feedback均衡のμ_N-radius<ρ/8。PDE/finite-noise comparisonとその全均衡への一様適用、Nの選択を要する解析側の主要未解決入力。TimeAgentFeedbackの連続性・存在だけでは導けない。 |
| `hnormal` | actual priorにおけるexact normality mass bound。good original typesの確率評価だけでは、追加型も含むE_l全体のこの命題にはならない。realizationへの接続が必要。 |
| `haddedBound` | 追加非正規化質量の上限。実際の補正・gate状態構成の質量計算が必要。 |
| `hχnonneg`, `hχmass` | 全BNEでχ≥0、Σχ=Λ。有限非負state kernelsから導ける一般補題はあるが、このactual E_lへの適用は入力のまま。 |
| `hdecomposition` | 全BNEのactual outcomeMassの完全なdecomposition。original statesの非正規化mass1とprior P_N、added statesのpartition、restrictionとの一致を具体構成から示す必要がある。 |

## 4. 監査上の結論

確認した宣言と依存証明の範囲では、793–852行の **固定N・全均衡一様化と定量的completionの含意** に数学的誤りは見つからない。実際のμ_Nの確率性・連続性と有限BNE存在を仮定から除去したことは実質的な進歩である。

一方で、`hlimit`と`hfeedback`をはじめとする上表の入力を満たすactual constructionが存在するとは、この定理から結論できない。完全検証の対象は「これらすべての明示条件が成立したならば、あるlで全BNE outcome diameterがρ未満」という含意である。主定理がLeanで閉じたとの記述には使えない。

このレポートは宣言の通常数式への復元と原稿照合を担当する。`ActualCompletion.lean`のbuild・axiom監査は親担当の統合ログを参照し、このレポートだけを新たな解析入力の検証証拠とはしない。

検査snapshot SHA-256: `a115b2205a1282e91c380a494973ede028d389dc1165b7fdb8730a89568cc902`。
