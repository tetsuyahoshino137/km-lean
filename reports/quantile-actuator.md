# 共通ラベルを用いた有限 actuator の実ゲーム検証

対象は最新版 `paper/260908main5.tex`。原稿は読取専用。Step 4（1399–1425）、Step 5（1427–1429）、任意有限人数への拡張（1525–1545）を直接確認した。

## 到達点

`KM.QuantileActuator.exists_uniform_actuator`（`KM/QuantileActuatorRealization.lean`）を Lean 4.24.0 / Mathlib v4.24.0 で実行検証した。依存公理は `[propext, Classical.choice, Quot.sound]`。`sorry`、`admit`、新しい未証明 axiom はない。

有限人数 I、各有限行動集合 A_i、相異なる既存プレーヤー R,C、R,C の相異なる high/low 行動、有限元タイプの正周辺を持つ実際の prior p を入力する。戦略プレーヤーは追加しない。任意の連続な相関目標

`target : C(ProbeNetwork.strategyDomain O A R, (∀ h : {j // j ≠ R}, A h.val) → ℝ)`

が確率分布を値に持つなら、任意 α>0、τ>0、出力 raw mass varpi>0 に対し、次を満たす **一つの具体的な有限 elaboration E** を構成する。

- 元タイプの単射な埋め込み。全元タイプは、正確率の全状態・全行動プロファイルで指定された g に正確に normal。
- 元タイプだけからなる状態の prior は p(t)/W。W=1+aρ+varpi、aρ<τ。補助回路の dummy output の raw mass ρ も aρ に含む。
- 各出力状態は同じラベル m の全相手最終タイプと元 recipient を配置し、prior は (varpi/Θ)/W。
- E の Bayesian equilibrium が存在する。
- **E のすべての BNE σ** で、実出力状態の共同行動分布 `outputLaw σ` と `target (originalPoint σ)` の TV が α 未満。

`originalPoint_own` と `originalPoint_other` は、目標への入力がこの同じ σ の実元タイプの行動確率であることを `rfl` で示す。自己入力を含む。元戦略と回路の均衡を別々に選んでつなぐ証明は用いていない。

## 実構成と原稿との対応

1. `CircuitForest` と `CircuitForestApproximation` は、全 CDF 用の有限 Expr を一つの forward 係数表へまとめる。全 Expr を固定してから、一つの共通 probe resolution Q を選ぶ。`ProbeForestRealization.every_bne_packed_output` は同じ実ゲーム・同じ σ で全 Expr の評価を与える。これは1395–1397の定数順序を保つ。
2. `QuantileExtensionLayout` は flag、score-read、constant、output を区別した有限状態添字と、flag/final/filler の型添字を明示する。状態の全観測プロファイルの単射性を全場合で証明した。空の unused fresh tag は `TrimFreshTypes` で取り除き、各残る型に正確率の到達状態を与える。
3. `QuantileExtensionExpectations` と `QuantileExtensionNumerators` は、実ゲームの**全状態**にわたる期待利得の分子を計算する。flag の high 分子は `(sourceHigh-midpoint)/Z`、low は0、unused actionは `-r/Z`。相手 h の最終分子は原稿1531–1533の telescoping score を Z で割ったもの。flags は読まれる状態で自身の利得0、最終タイプは出力状態で自身の利得0。
4. `QuantileExtensionEquilibrium.flag_binary` と `final_best_response` は、この実分子から全 BNE の BinaryBR（同点を含む）と最終 score の最大化を導く。
5. `FiniteLabelScores` と `JointQuantileTV` は、clean label で全相手が**同じ joint profile の成分**を選ぶことを導く。unclean label では任意の相手混合を許す。結論は原稿と同じ `2*K*γ + 3*K/Θ`（K=|A_-R|-1）。目標に積分布の制約はない。相関は共通の prior label の混合による。
6. `QuantileActuatorEvaluation.every_bne_joint_tv` は、上の有限計算を実 own-input probe network に接続する。

## 明示した別実装

原稿の一括配置を Lean では二段階の actual elaboration として記述した。ただし、均衡の選択を二段階で行うものではない。

基底は元タイプの利得を0にした一つの ProbeNetwork。そこへ全 flag/final と出力状態を追加する。最終 E では元タイプに指定の g を**古い状態と新しい状態の両方で**設定する。古い helper は新状態で自身の利得0を受け取る。`FiniteExtensionTransfer` と `NormalFiniteExtension` は、最終 E の任意の BNE の restriction が、基底0利得ゲームの BNEになることを実分子の正の一律 scaling から証明する。基底の元タイプは利得0なので任意戦略が BR。この restriction は与えられた同じ σ を型上で制限する関数であり、別の均衡を選ぶ存在命題ではない。

基底の existing network API が要求する単一 dummy output は raw mass ρ として残し、補助予算に計上する。二つの正規化を掛けた W は厳密に `1+(baseCount+1+extensionAuxCount)*ρ+varpi`。これは `QuantileActuatorMassAlgebra` と実 prior の計算で確認した。

constant 状態の最終役への利得は相手の行動によらない定数で実装した。filler 自身の利得は0/1の有限表で、active helper の利得は filler 行動に依存しない。期待値と全 BNE の評価は filler の混合に一様であり、その純粋性を前提としていない。第三者の元タイプ座標は既存 ManyGateNetwork の direct read を使い、R 自身の座標だけ probe で転送する。原稿1527の第三者も probe に通す配置とは異なるが、全入力に対する同じ評価と誤差境界を実証している。

## 検証済みの状態・質量インターフェース

`QuantileActuatorMass` / `QuantileActuatorInterfaces`:

- `originalType_injective`, `game_finite`, `original_prior`, `fullWeight_eq`, `fullWeight_pos`。
- `output_prior`, `output_mass`, `outputLaw_probability`。
- `physical_output_measure`：各 joint action a について、実 output-state prior と相手の実行動確率の積をラベル全体で足した値が `(varpi/W)*outputLaw σ a`。
- `outputState_injective`, `output_ne_original`, `output_recipient`。
- `originalPoint_own`, `originalPoint_other`。

各 elaboration は具体的な有限型・有限 prior・有限利得表を持ち、正周辺・有限利得の条件は構成から閉じている。困難な実装条件を未証明の型classやstructureのフィールドとして受け取っていない。

## 判定と残る範囲

この範囲で、原稿 Step 4 の数学的誤りを新たに認定した箇所はない。有限添字への書き換え、有限和の整理、normalization の計算は通常の省略を埋めた部分。0利得基底への restriction と dummy output の予算算入は上記の**別実装**。

Lean 側では、有限 Pi 型の Fintype を生成する DecidableEq の違いが全く同じ有限和の型照合を膨らませる障害があった。相手 subtype の DecidableEq を `fun a b => Classical.propDecidable (a=b)` に統一し、必要箇所で Fintype の一意性による `convert` を用いて解決した。数学的仮定は追加していない。

この定理は **単一 recipient の actuator の完成**。複数 good/bad actuator の同一ゲームへの合成、各 original type の最終 numerator の合成と Proposition(c) への結線は他モジュールの次工程であり、この定理だけで Proposition(c) または主定理の全実装が完了したとは主張しない。

## 複数 actuator 合成への追加インターフェース

`KM/FiniteBlockMass.lean` と `KM/QuantileActuatorBlocks.lean` を追加し、次も実行検証した。

- `output_payoff_sum`：任意の実 strategy σ と任意の相手 payoff function V に対し、実出力状態の prior を重みとした期待 V の有限和が `(varpi/W) * ∑a outputLaw σ a * V a` に等しい。recipient の任意 own action は V に固定して代入する。BNE 仮定は不要。
- `residualMass`：実 E の全状態のうち、元状態の埋め込みにも designated common-label output の埋め込みにも属さない状態の prior の和。
- `residualMass_eq`：この残余質量は厳密に `aρ/W`。原状態・出力状態の単射性と非交差性、および全 prior の和1から導いた。
- `residual_rawMass_lt`：構成時の `aρ<τ` から、`W*residualMass<τ`。dummy output を含む全残余状態を数える。

複数成分用には `exists_uniform_actuator` の g 引数を0にして呼ぶ。この **実 component E の全 original type** が normal0 であることを同じ existence theorem が返す。merged game の original payoff table をあとから割り当てても、component helpers の incentive 計算には入らない。merged BNE の component restriction は `FiniteComponentMergeEquilibrium` 側の担当であり、本報告の出力評価と質量式はその restriction にそのまま適用できる。

`KM/QuantileActuatorOutputLaw.lean` はさらに、一般の実出力ブロックから定義された `FeedbackOutputLaw.law` と、この単一 actuator の `outputLaw` が関数として一致する `actual_output_law` を証明する。分母となる実出力質量は `varpi/W>0` (`actual_output_mass`, `actual_output_mass_pos`)。これは全 strategy に成り立ち、BNE や条件付き分布の同一性を入力しない。したがって一般 merge 側の payoff/TV 評価へ既存の common-label TV 評価を直接接続できる。`logs/quantile-actuator-output-law.log` は Lean 実行終了コード0、標準3公理のみを確認した出力である。
