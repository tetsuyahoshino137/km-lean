# Time-agent action law の product / mixture TV 部分

数学的基準は読み取り専用の `paper/260908main5.tex` のみ。対象は `cor:time_agent_diameter` の 737–747 行、753 行および有限人数拡張の 918–920 行である。原稿は変更していない。

## 証明結果と範囲

`KM/ProductTV.lean` で、任意の有限 player 集合 I と、player ごとに異なる有限 action set A_i について

```text
TV(∏_i p_i, ∏_i q_i) ≤ ∑_i TV(p_i,q_i)
```

を証明した。さらに、共通有限 path weights による混合の TV convexity、日付平均の TV 評価、共通 path の内部で形成した product law を平均する full action law、および全 candidate control profiles の sSup diameter 評価を証明した。

最後の diameter/rate 定理は、全候補・全 path・全 date で canonical controls との差が小さいことを**明示的入力**として持つ。PDE comparison がこの入力を成立させること、feedback equilibria がその adapted solutions を与えることは、このファイルでは未接続であり、corollary 全体や主定理の完全検証とはしていない。

## 原稿と定理の対応

| 原稿行 | Lean 定理 | 内容 |
|---|---|---|
| 742 | `jointLaw_isProbability` | 全 player の product law が確率ベクトルになる |
| 742–745 | `jointLaw_tv_eq_single` | 一つの marginal だけを交換したとき、joint TV がその marginal TV に等しい |
| 742–745、920 | `tv_jointLaw_le_sum` | finite-set hybrid 帰納法で、全有限人数の product TV ≤ marginal TV の和 |
| 742–745 | `independentAction_tv_le` | 実 Model の `DiscreteProb` と `independentAction` に直接接続した product estimate |
| 747 | `tv_actionMeasure_le`, `tv_actionMeasure_le_uniform` | 共通 path weights による混合 TV ≤ weighted TV。重みの非負性・質量を実際に使用 |
| 742、747 | `tv_uniform_date_average_le`, `uniformDateWeight_isProbability` | 1/N の date 平均は probability、平均の TV ≤ TV の平均 |
| 742、747、918 | `sharedPathDateLaw_eq_full_date_sampling` | date-average controls の product を path 平均した式と、全 path・全 player dates を同時に足す joint sampling 式の同一性 |
| 747 | `coordinate_abs_le_euclidean_norm`, `tv_le_card_mul_euclidean_norm` | Euclidean control block から coordinate error と TV への明示的評価 |
| 747 | `sharedPathDateLaw_tv_le` | path、player、date の全ての有限和を保った TV 上界 |
| 747 | `sharedPathDateLaw_tv_le_of_coordinate_bound` | coordinate error≤r_i なら full action-law radius≤Σ_i card(A_i)r_i/2 |
| 747 | `sharedPathDateLaw_candidate_diameter_conditional` | 同じ canonical law を比較対象として、全 candidate pair の sSup≤Σ_i card(A_i)r_i |
| 747 | `sharedPathDateLaw_diameter_of_euclidean_control_bound` | 原稿の Euclidean block error bounds から上記 sSup への直接接続 |
| 738、747、753 | `sharedPathDateLaw_diameter_rate_conditional` | coordinate error≤C N^(−β/2) を入力に、sSup≤(Σ_i card(A_i))C N^(−β/2) |

## 共通 noise と依存関係

本ファイルの full law は、式として

```text
Σ_ω w(ω) ∏_i [Σ_k dateWeight_i(k) s_i(k,ω)(a_i)]
```

と定義している。product は**共通 path ω ごとの条件付き law の内部**にあり、path 平均より内側に置いている。一般に誤っている `E[∏_i Z_i] = ∏_i E[Z_i]` は使っていない。

`sharedPathDateLaw_eq_full_date_sampling` は、同じ path を全 player が共有したまま、条件付きで独立に選ぶ日付の有限和を展開する恒等式である。path を跨ぐ独立性、Markov 性、equilibrium uniqueness は、どの定理でも仮定していない。

各 date control、date weights、path weights が確率ベクトルなら、full law も確率ベクトルになることを `sharedPathDateLaw_isProbability` で証明した。supremum 定理では candidate 集合の非空性を明示しており、候補や equilibrium の存在を無証明に断定していない。

## 数学的誤り・省略・別証明・実装障害

- **数学的誤り:** この担当範囲の product-TV と mixture-TV 推論には、確率重みおよび canonical control bound の明示的入力の下で矛盾を検出していない。
- **未検証義務:** canonical recursion/PDE の存在、noise comparison、全 feedback equilibria に同じ control bound が成立すること、元 type/date information structure と action law の対応は別の義務。レート定理の `hclose` は、それらを無証明で隠すための公理ではなく、未充足の明示的仮定である。
- **原稿の省略を展開:** hybrid argument は一座標交換の TV 等式と有限集合上の帰納法に展開した。全候補に対する radius から全 pair の sSup diameter を作る際は、非空性と上界の意味を明示した。
- **別証明・定数の明示:** 原稿の「有限次元なので全 norm は同値」という箇所を、`|coordinate|≤Euclidean norm` と `TV≤card(A_i)·norm/2` の実証に置き換えた。定数は最良とは限らないが、有限 action set のみに依存する。
- **実装障害:** dependent finite types 上の積の展開、pointwise functions の eta 展開、1/N 平均の書換えを調整した。局所 DecidableEq instance に固有名を付け、同じ namespace の他モジュールと内部名が衝突しないようにした。追加数学仮定や証明穴で処理していない。

## 再実行

```text
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.ProductTV
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/product_tv_audit.lean
```

build と主要11定理の公理監査結果は `logs/product_tv_build.log`、`logs/product_tv_axioms.log` に保存する。

2026-09-09 の実行結果: build と監査はいずれも exit 0。監査対象11定理は全て標準基礎依存 `[propext, Classical.choice, Quot.sound]` のみだった。担当ファイルに `sorry`、`admit`、ユーザー定義 `axiom` 宣言はない。
