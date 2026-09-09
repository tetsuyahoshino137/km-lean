# Section 5 completion の形式化範囲

数学的基準は読み取り専用の `paper/260908main5.tex` のみ。以下の「原稿行」はこのファイルの行番号であり、元ファイルは変更していない。

## 結論と検証範囲

固定 N における completion の論理・確率・上限評価を Lean 4 で証明した。実モデルに接続した中間定理 `KM.finite_construction_conditional` は、明示した構成入力の下で、ある一つの実装指数 l について有限 ε-elaboration・BNE 非空・**実際の全 BNE outcome の supremum ≤ 7ρ/8 < ρ** を結論する。

これは**条件付きの中間定理**である。有限 elaboration 列の構成、有限ゲームの BNE 存在定理、realization (c)、解析的な feedback outcome 評価、normality と prior の構成上の性質は、このファイルで証明したと主張していない。これらは theorem の引数に列挙し、以下でも説明している。主定理全体の完全検証ではない。

## 原稿との対応

| 原稿行 | Lean の定理・定義 | 証明内容 |
|---|---|---|
| 74–81 | `IsProbability`, `tv`, `coordinate_abs_sub_le_tv`, `two_coordinates_le_one` | finite real probability vector、half-L1 の TV、単一点差、異なる二点の質量和 |
| 793 | `probabilitySimplex_compact`, `dependent_strategy_space_compact`, `dependent_strategy_space_firstCountable` | 有限 action simplex と、action set が座標ごとに異なる有限積の compactness・first countability |
| 793–797 | `feedback_residual_set_closed` | 原稿の有限 max を含む残差零条件が連続性から閉集合になる |
| 799 | `limit_set_nonempty` | 全指数の集合が非空なら、compactness と明示した limit property から F 非空 |
| 801 | `extend_subsequence_selection` | injective subsequence の全ての値を保ち、未選択指数を任意の有効な値で補充 |
| 801 | `selectionLimitProperty_of_bne_sequence_limits` | restriction の選択列から、各指数でその restriction を与える実際の BNE を選択。異なる l で type sets が変わっても扱う |
| 801 | `eventually_all_mem_of_selection_limits` | bad BNE restriction の増加指数列、上記補充、compactness、閉補集合を用い、最終的な **全 BNE** 包含を証明 |
| 803 | `continuous_finite_action_law`, `continuous_tv_right` | 有限和・有限積の ex ante law の連続性、TV radius の連続性 |
| 803–811 | `fixed_level_uniform_tv` | fixed compact X の全 BNE restrictions について、最終的に TV < ρ/4 |
| 817–819 | `exists_implementation_index` | 全 BNE 一様性と τ_l < min(ε/4,ρ/16) を同じ l で実現 |
| 821–827 | `implementation_budgets` | abnormality < 3ε/4 < ε と Λ_l < 3ρ/16 の数値計算 |
| 830–836 | `actionMeasure_mass`, `full_action_decomposition` | 元状態と追加状態の disjoint union 上の有限和から分解を導出、χ の総質量も実証 |
| 830–836 | `Elaboration.outcomeMass_decomposition_of_state_partition` | 実モデルの状態全体との同値 `S ⊕ T ≃ E.State` と prior weights から、実 `E.outcomeMass` の分解を導出 |
| 838–842 | `addedOutcome_tv_le`, `added_mass_fraction_le`, `addedOutcome_zero_mass`, `Elaboration.outcomeMass_tv_le_of_state_partition` | Λ=0 を含め TV ≤ Λ/(1+Λ) ≤ Λ。実モデルの action randomization kernel でも成立 |
| 844–846 | `full_outcome_radius` | 各完全 outcome の TV radius < 7ρ/16 |
| 848–852 | `outcomeDiameter_le_of_radius`, `completion_sup_bound_conditional` | 全 pair を対象とする実数 supremum の ≤ 7ρ/8 < ρ |
| 782–852、947–960 | `finite_construction_conditional` | 上記を実 `Elaboration` の定義と結合した条件付き completion |

## 実モデルに接続した定理の未充足入力

`finite_construction_conditional` は次の内容を明示的な引数として受け取る。

1. 固定した元 strategy space X、列 E_l、各 strategy の restriction map、feedback set F、original action law と比較 law。
2. 数値 ε,ρ > 0、ε_* ≥ 0、Kε_* と Dκ の ε/4・ρ/16 budget、τ_l → 0。
3. **各 E_l が有限で、実際の BNE が少なくとも一つあること。** 有限性を根拠に未証明 Nash 存在を自動適用したことにはしていない。
4. **realization (c) の全選択列・部分列極限の性質。** `SelectionLimitProperty` は定義であり、公理や無証明定理ではない。通常の BNE 列で書いた (c) からこの入力を得る選択論的な変換自体は `selectionLimitProperty_of_bne_sequence_limits` で証明している。
5. original law の連続性・確率ベクトル性、および **全 feedback equilibria に対する radius < ρ/8**。後者は原稿の解析的命題の入力である。
6. **実際の exact-normality eventMass の下限**、追加状態比率の上限。
7. 各 BNE の χ 非負性・総質量 Λ_l・実 full outcome の分解。この最後の確率計算は、構成された prior が原稿の重みを持つとき `outcomeMass_decomposition_of_state_partition` から証明できる。ただし、原稿の helper construction がその prior を実際に生成することを本ファイルだけで証明したとはしていない。

入力を成立させれば得られる結論は、一つの l についての `(E l).IsFinite`、原稿どおりの `(E l).IsEpsilonElaboration g ε`、BNE 存在、`(E l).outcomeDiameter ≤ 7 * ρ / 8`、`(E l).outcomeDiameter < ρ` である。outcomeDiameter は arbitrary selected law の距離ではなく、実モデルの全 BNE pair からなる集合の sSup である。

## 数学的誤り・省略・別証明・実装障害の区別

- **数学的誤り:** この担当範囲の completion 推論には、上記の入力が成立する限り、反例や矛盾を検出していない。個々の pair の strict bound から supremum の strict bound を直接推論せず、原稿の `sup ≤ 7ρ/8 < ρ` をそのまま証明した。
- **省略の明示:** 原稿 801 行の「選ばなかった指数では任意 BNE を選ぶ」を `extend_subsequence_selection` と実 BNE witness の選択で展開した。BNE 存在と realization (c) 自体は独立した未検証義務であり、completion がその証明を代替することはない。
- **別証明:** 838–842 行の TV 評価は Λ の正負分岐を用いず、`|(χ(a)−Λp(a))/(1+Λ)| ≤ (χ(a)+Λp(a))/(1+Λ)` を全 a で足す。右辺の和が `2Λ/(1+Λ)` になるため half-L1 が `Λ/(1+Λ)` 以下になる。χ/Λ を定義しないので Λ=0 も同じ証明で扱い、さらに χ=0 と完全 law=original law も別定理で証明した。
- **実装障害:** Lean 名称曖昧性、型クラス解決、定理宣言前の局所 `omit` と文書コメントの配置を調整した。これらは Lean 実装上の問題であり、数学的な追加仮定や原稿修正で回避したものではない。

## 再実行

project root で以下を実行する。

```text
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.TotalVariation KM.Compactness KM.Completion KM.FiniteConstruction
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/completion_audit.lean
```

`scripts/completion_audit.lean` は、TV 評価、零質量、未選択指数補充、一様化、実 action-law 分解、実モデル completion の推移的公理依存を表示する。ユーザー定義公理、未完了証明、`sorryAx` を許容する意図はない。Lean/Mathlib の標準基礎依存（`propext`, `Classical.choice`, `Quot.sound`）は、新しい数学的主張を無証明で追加することとは区別する。

2026-09-09 の実行結果: 上記 4 モジュールの build は成功（exit 0）。公理監査も成功（exit 0）し、監査対象 10 定理は全て標準基礎依存 `[propext, Classical.choice, Quot.sound]` のみだった。出力は `logs/completion_axioms.log` に保存した。担当 Lean ファイルに `sorry` / `admit` / ユーザー定義 `axiom` 宣言はない。
