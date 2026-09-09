# 合成利得・分子・出力誤差・精度列の意味監査

対象は現行 `260908main5.tex` の Stage 2–5（1452–1503 行）と多人数構成（1525–1545 行）、現行 Lean の `FeedbackMergedPayoff`, `FeedbackMergedNumerators`, `FeedbackMergedOutputError`, `FeedbackActuatorMergedInputs`, `FeedbackActuatorSequence`。定義と証明を読み戻し、依存する状態埋め込み・正規化・分子・ideal output も確認した。原稿は読取専用。実装担当者が編集する `FeedbackMergedUniformError` と `FeedbackMergedRawScores` は読取のみであり、変更していない。

## 判定

監査した宣言に数学的な不整合は見つからなかった。任意の元利得表を指定した一つの実有限ゲーム、その任意の BNE、全 component に共通の元戦略という量化を維持している。good の exact normality、bad の指定 block 以外での利得ゼロ、全状態の分子分解、実 joint law の TV 評価、原 prior 一回分の質量、各 output mass の補正、精度列で消える項の区別は、それぞれ定義と証明で確認できる。

ただし、この監査の主要宣言は、実際の output approximation の完成と、一般有限合成ゲームの厳密な分子・誤差公式の完成を確認するもの。これらを一つの actual numerator 近似定理へ代入し、ideal score と一致させ、全 BNE 部分列の極限へ渡す最後の統合は監査時点で別担当の実装工程にある。この報告をもってその未接続部分まで完了したとはしない。

## 利得表と exact normality

`FeedbackMergedPayoff.originalPayoff`（22 行）は実際の有限状態・行動表である。自分の型が original で good なら、状態の種類に関係なく `g i a` を返す。`originalPayoff_good` と `game_good_normal`（28、70 行）は全状態・全 full action profile に対してこれを示す。output、probe、read に限った normality や、均衡で使う行動だけの一致ではない。原稿 1452、1461、1487、1543 行の条件を満たす。

bad original の利得は embedded output state に一致する項だけの和であり、全 original state と全 residual state ではゼロ（33、57 行）。`FeedbackMergedOutputStates.outputState_injective` は component 内の label 単射と、少なくとも一つの private helper 型を使い、component 間も含む出力状態の単射性を証明する。このため一致する複数ラベルの利得が意図せず足されることはない。

一般 payoff モジュールだけでは「その original がどの block に現れるか」は明示的な状態条件である。実 family の `FeedbackActuatorMergedInputs.output_original_iff`（72 行）は、その output に現れる original が block の指定 recipient と同じ場合に限ることを実証する。他の全プレーヤー位置は非 original helper である。`FeedbackActuatorIdealOutput.ownBlocks` がこの一致条件を有限 block 集合に直す。したがって bad original が他の recipient の output から利得を受け取る余地はない。

`badBlockPayoff`（90 行）は指定 recipient の指定 nonreference action に限って `2*M*(1_high-1/2)`、他の自分の行動・他プレーヤーにはゼロ。`blockPayoff` は各 bad block に固定した `M` とその action を渡す。`rawIdealOutput_bad` は reference action も含む全 action の和が、原稿 1476 行の `P_i(t_i)*(w_a-w_ref)` になることを証明する。

## 多人数 binary output の別実装

原稿 1541 行は、bad block の designated opponent を binary にし、残る相手を固定すると記す。Lean の `FeedbackActuatorFamily.target` は全相手の `highProfile` と `lowProfile` の二点混合を使用する。これは原稿のこの配置とは異なる。

しかし recipient の `badBlockPayoff` は、異なる既存プレーヤー `otherPlayer i` の high 指示だけを読む。`binary_target_payoff` が、この二点混合に対する期待値を厳密に `2*M*(q-1/2)` と計算している。残る相手の行動変動は recipient payoff に影響しない。目標は共通ラベルから実現する joint law のままであり、他相手の独立性を仮定しない。よって同じ payoff 効果を持つ別実装であって、数学的な欠落ではない。

## 同一ゲーム・同一 σ・同一元戦略

合成型は `original ⊕ Σ component, privateHelper` であり、original は共有し、helper は component ごとに private tag を持つ。`FiniteComponentMerge.payoff` は自分が original なら指定した global table、自分が helper ならその component の実 payoff を使う。

`FiniteComponentMergeEquilibrium.helper_numerator` は任意の戦略・任意の行動について helper の分子が component 分子の正の一律倍であると示す。したがって `restriction_bne` は同じ merged BNE を全 component に制限できる。generic lemma の normal0 条件は actual family の `original_normal` により満たされる。original に実際の good/bad table を割り当てても、この helper の利得式は変わらない。

`FeedbackActuatorMergedInputs.originalStrategy_restriction`（172 行）は全 component の元戦略が同じ `mergedOriginalStrategy σ` になる関数等式である。`every_bne_simultaneous_outputs`（195 行）はこの等式を使う。局所補題の `happrox` は `∀ k σ, component.IsBNE σ → ...` であり、存在的に選んだ component 均衡の性能ではない。

最終 `exists_simultaneous_outputs`（213 行）は、固定 target から `exists_component_family` と単一 actual quantile actuator を実際に呼んで `happrox` を消去する。結論の順序は `∃ family, ∀ originalTable, ∀ σ, merged.IsBNE σ → ∀ block, TV<α`。target の連続性・確率性は実装対象として明示するが、近似評価や BNE transfer を未証明の入力に残さない。自己入力も含む元座標の輸送は `circuitPoint_is_originalStrategy` で同じ戦略に一致する。

## 原 prior 一回分と output mass の補正

固定 block 集合上の正の raw 合成重みを `θ_k`、component の正規化定数を `W_k` とすると、実際の確率混合重みは `θ_k*W_k/Z`、`Z=∑k θ_k*W_k` である (`FiniteComponentMergeNormalization:11–28`)。

各 component の all-original profile は prior `p(t)/W_k` を持つ。shared original state への pushforward はこの質量を足し、`∑θ_k=1` により合成後は正確に `p(t)/Z` となる（74 行）。original state が block 数だけ重複することも、元 prior の相関構造を変えることもない。

各 component に渡す output raw mass は requested physical mass を `θ_k` で割ったもの。`normalized_requested_output`（41 行）により、その合成後の質量は `physicalMass_k/Z` になる。actual family の `component` 定義でもこの除算を実際に使う。good は `λ*P_i(t_i)`、bad nonreference block は `P_i(t_i)` である。

`mergedNormalizer_eq`（153 行）は

`Z = 1 + ∑k θ_k*auxMass_k + RealizationMassAccounting.outputMass`

を返す。`auxMass` は実 component の内部 raw mass であり、実 residual mass は `QuantileActuator.residualMass_eq` で `auxMass_k/W_k`。generic `FeedbackMergedResidualMass` は actual prior の有限和から residual の混合式を導く。original・designated output・residual の三分割により dummy output や probe/read の残余を落とさない。

## 分子と joint TV 誤差

`FeedbackMergedNumerators.numerator_decomposition`（45 行）は実際の `expectedPayoffNumerator` の全状態和を、original、designated output、残余の三つへ分割する。各分子は型の一致指示、実 prior、相手の実 mixed action の積、実 payoff を持つ。条件付き期待の分母を独自に省いた別の payoff ではなく、既存 `Elaboration` の分子そのものである。

bad は original と residual が厳密にゼロ（69–86 行）。good は残余の絶対値が residual probability と元利得の上界の積以下（109 行）。この上界は全戦略に一様である。元状態の分子は `FeedbackMergedOriginalNumerator` で元 prior と同じ元戦略からの base numerator に一致し、`Z` を掛けると元の raw numerator に戻る。

`FeedbackOutputLaw.law` は実出力状態における prior と相手行動確率の積の和を、実出力質量で割った確率分布である。`QuantileActuatorOutputLaw.actual_output_law` により、これは既に TV 評価済みの common-label law と一致する。任意混合を含む全戦略で成り立つ同一性である。

`FeedbackMergedOutputError.outputNumerator_eq_laws`（37 行）は出力分子を actual component restriction の joint law による期待値へ変形する。`hJ` は固定状態の recipient 一致、`hmass` は実出力質量の正値であり、戦略に依存する incentive 条件ではない。`outputNumerator_error`（73 行）は期待利得差を `2 * weight * mass * payoffBound * TV` の和で抑える。target に積分布の条件はなく、相関を保つ joint TV を使う。

`good_numerator_error` と `bad_numerator_error`（99、123 行）はそれぞれ残余誤差あり・なしの結論を返す。これらは一般有限データの条件付き誤差公式であり、actual target への一様 TV 近似を勝手に仮定して「最終実装済み」としてはいない。

## 正周辺と内部有界性

全型の正周辺は `FiniteComponentMerge.game` の構成時に、実 component の到達可能状態と正の混合重みから証明される。余分な unsupported helper 型を放置する構造ではない。実 family の型は各段階で有限であり、`mergedGame_finite` と `mergedGame_bne_exists` が具体的なゲームについて返る。

`FiniteComponentMerge.payoff_bounded` は有限な全 player/action/state 表の絶対値の和を使って、一つの実ゲーム内部での上界を構成する。helper payoff は内部 mass を小さくすると大きくなり得るため、段階 `l` 全体で共通の payoff bound は主張しない。これは原稿 1492 行の「各有限構成の内部で有界」と一致する。original の good bound と bad の固定 `M` は後の分子誤差定数に用い、helper の増大する bound と混同しない。

## 固定順序と消える項

現行 `FeedbackIdealScores` は `V` 等を先に選び、その後固定 `N,ν,η,s` の有限問題で `M,q,r` を選ぶ。bad の `M` は全 original strategy 上の feedback 差を一様に抑える値で、原稿 1467、1517 行どおり回路精度より前である。

`FeedbackActuatorSequence.exists_actual_sequence`（61 行）は固定したこれらの target と `lam` に対し、`α_l=τ_l=1/(l+1)` と一つの全 family 列 `P_l` を選ぶ。各段階の任意 original table と全 BNE に対する同時 TV 評価を返す。列の各項を選ぶ choice は circuit/prior の存在証明へのものであり、均衡選択ではない。

`fixed_error_tendsto B G` は任意の固定実数係数について `Bα_l+Gτ_l→0` を証明する。`B,G` は固定有限問題と `M` に依存してよいが、後で発散する helper payoff bound をこの固定係数として代入することは認めていない。

内部補助 raw mass は `τ_l` 以下で消える一方、全追加 raw mass `Λ_l` が消えるとは主張しない。固定 output budget は `Z_l` の厳密式に残る。これは原稿 1478–1485、1505–1515 行の区別を保つ。

## 実行確認と未接続の境界

`logs/merged-payoff-semantic-audit.log` は、主要11宣言の再帰的公理を調べる実行記録である。Lean 4.24.0 の実行は終了コード0で、全11宣言が `propext`, `Classical.choice`, `Quot.sound` のみを使用する。意味監査は公理出力とは別に、上記の実定義と証明を読み戻して行った。

監査時点の `UniformError` / `RawScores` は、generic `htv`、recipient 集合、actual mass 等を露出した中間定理を提供する段階である。actual family の TV・出力質量・residual mass・ideal score の等式をすべて同じ actual E に代入する最終宣言は別担当が接続中。これを未検証の数学的仮定として最終宣言へ残さないことが完了条件である。

今回の範囲は `Nontrivial I`、各 action 型 `Nontrivial`、`N>0`、`lam>0`。原稿の `κ=0` における good block 省略や arbitrary prior / player ごとに異なる good 集合の最大一般性までは、この actual time-agent sequence の宣言は述べない。主定理の正パラメータ分岐に必要な範囲とは区別する。

## 監査後に追加した actual mass/law 接続

別担当の最終集計を支援するため、新 `KM/FeedbackActuatorBlockMass.lean` に4補題を追加した。`family_output_mass` は actual component の generic output mass を `(physicalMass/mixWeight)/normalizer` と同一視し、`family_output_mass_pos` がその正値を返す。`family_residual_mass` は actual component の全残余状態の質量を `auxMass/normalizer` と同一視する。`family_actual_law_eq` は generic output conditional law と actual family の quantile outputLaw の関数等式を返す。いずれも既存の実構成の式からの特殊化であり、BNE や incentive を入力しない。

4補題とも Lean 実行終了コード0、標準3公理のみ (`logs/feedback-actuator-block-mass.log`)。これにより上で挙げた質量と law の actual 代入は閉じた。全 BNE TV の recipient 座標輸送と、全分子を ideal H へまとめる最後の集計は引き続き別担当の接続工程である。
