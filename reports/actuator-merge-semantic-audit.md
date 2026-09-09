# Actuator・成分合成・ideal score の意味監査

## 対象と結論

最新版 `260908main5.tex` の exact normality（87–95）、actuator Step 3–5（1395–1429）、good/bad realization（1440以降）、多人数の共通出力（1525–1545）と、以下の**現在の定義・最終宣言・証明本体**を読み戻した。以前の報告や他モデルの判断を正しさの根拠にはしていない。

- `KM/QuantileActuatorRealization.lean:25`：`exists_uniform_actuator`。
- `KM/QuantileActuatorConstruction.lean`、`QuantileActuatorEvaluation`、`QuantileActuatorInterfaces`、`QuantileActuatorBlocks`。
- `KM/FiniteComponentMerge.lean`、`FiniteComponentMergeEquilibrium.lean:70`、`FiniteComponentMergeLaws`、`FiniteComponentMergeNormalization`。
- `KM/FeedbackIdealScores.lean`、特に `idealScores` と `generic_fixed_extension_ideal_scores`。

監査した宣言の範囲で、数学へ戻したときの不整合は見つからなかった。単一 actuator の全 BNE 性、同一 merged BNE から全成分への restriction、元状態の mass の一回だけの計上、good/bad ideal score の全同点を含む最大化集合の一致は、以下の理由で意味を保っている。

これは現在作業中の `FeedbackActuatorFamily` と `FeedbackMergedPayoff` の完成を先取りした判定ではない。固定 time-agent 戦略と各 component の入力座標の結線、全 output block の最終 original numerator の合成は、それぞれの実装が完成した後に確認する必要がある。

## 1. 「すべての BNE」は同じ実ゲームについてか

`exists_uniform_actuator` は、まず γ,e,Q,Θ,ρ を存在量化し、その値から決まる一つの `game ...` について、有限性・元 embedding・normality・prior・BNE の存在を述べた後、**同じ `game ...` の全 strategy σ** に対して `IsBNE σ → TV<α` を述べる（Realization 28–42）。精度に応じて E を変えることはあるが、σ に応じて E や定数を選び直す量化順序ではない。

基底回路・flag・final の評価に使う strategy もこの同じ σ である。0利得の基底へ移す `restriction` は型の埋め込み上で σ を評価する関数。別のゲームから均衡を存在量化して選ぶ操作ではない。

合成側はより明示的である。`FiniteComponentMerge.restriction σ k i t = σ i (embedType k i t)`。`every_bne_restricts_to_all_components` は一つの merged σ を入力し、`∀ k, E_k.IsBNE (restriction σ k)` を結論する。個々の成分で独立に均衡を選んでから合わせる主張ではない。

## 2. 自己入力と共有された元戦略

単一 actuator の入力空間は `ProbeNetwork.strategyDomain O A R`。これは元の各タイプ・各行動の確率を、R の座標と他プレーヤーの座標に分けて列挙した有限積の simplex であり、helper の strategy は目標関数の入力に含めていない。

`originalPoint_own` と `originalPoint_other` の両等式は `rfl` であり、入力の各座標は実 σ の `originalType i t` における行動確率そのもの。R 自身の座標は actual threshold probe を経由し、全 BNE・任意 probe tie で誤差≤1/Q。他プレーヤーの元座標は直接読む。全 CDF は共通 forest と共通 Q のもとで計算される。

合成後は `restriction_original` により、任意 k の元座標が同じ merged σ の `.inl o` に一致する。従って component ごとに元戦略が異なるという問題はない。R が component ごとに違えば座標の並びは変わるが、並べ替え後に表す元 strategy は同じである。この最後の time-agent 側との実際の型変換は family 接続で明示的に行う必要があり、本監査では未完成の変換を既証明とは扱わない。

## 3. 共通出力は任意の相関を表すか

目標の型は `Joint → ℝ`、`Joint = ∀ h≠R, A_h`。`IsProbability` 以外に積分布の仮定はない。`c : Fin(K+1) ≃ Joint` は全 joint profile の列挙であり、各相手の周辺分布だけを別々に列挙するものではない。

一つの label m の出力状態には、R の recipient と、全相手 h の **同じ m を持つ final type** が入る。全 final type は同じ R flags D_ml の telescoping score を最大化する。clean label では一つの profile c_p の全成分が同時に強制される。

固定 m の行動分布は行動戦略の独立混合からなる積分布。相関は label を prior で混合することから生じる。unclean label では任意の flags/final/helper 混合を許し、label の総質量で TV を評価する。`JointQuantileTV` の上限 `2Kγ+3K/Θ` はこの joint law についての上限である。

`physical_output_measure` と `output_payoff_sum` は、抽象な分布を名付けただけでなく、実 output-state prior と実 σ の積を取った有限和に一致することを示す。後者は BNE を仮定せず任意 V に対して成立するため、任意の recipient own action を固定した payoff table を V に代入できる。

## 4. global good/bad original payoff に変更した後の transfer

合成型は `O_i ⊕ (Σ k, Helper_{k,i})`。`Helper_{k,i}` は component 型のうち元 embedding の像でない型の**補集合 subtype**であり、意味不明な任意の helper 分類を仮定していない。すべての helper に k の私有タグが付く。

ある状態が helper k を含むなら、その観測状態に正質量を送れる atom は成分 k のものだけ。成分内の state embedding は単射。この二点により、merged helper の分子は全 σ・全 action で q_k 倍（Equilibrium 44–66）、周辺も q_k 倍であり、conditional interim payoff は成分と完全に等しい（Laws `helper_interimPayoff`）。q_k>0 なので best response を保存する。

merged original payoff は `u : i → ActionProfile → MergedState → ℝ` という一つの固定表で、任意に選べる。`payoff` は own type が original の場合だけ u を使い、helper の場合は成分の own payoff を使う。従って good original に全 supported state で g、bad original に自分の output block 用の表を与えても、helper の分子計算は変わらない。

component original が normal0 であることは transfer の明示的な前提 `hzero` である。これは空虚な言い換えではなく、component を `exists_uniform_actuator ... (g := 0)` で実際に構成すると、その同じ E の全 original type について定理から得られる。0分子の original は任意 strategy を BR とするため、元タイプの merged BNE 条件を component に移す必要はない。helper の BNE 条件だけを正 scaling で移している。この論法に均衡選択はない。

有限な状態・行動・型の全表から `payoff_bounded` が構成され、正 q_k と component の実正周辺から merged の全正周辺を証明している。u は σ を引数に取らないので、戦略依存の payoff を許してしまった定義でもない。

## 5. normality の量化範囲

Lean の `Elaboration.IsNormal` は、own type が指定 original type に等しく、prior が正であるすべての full state と、すべての full action profile を量化する（`KM/Model.lean:155`）。これは原稿87–95の supported-state exact normality と一致する。

単一 actuator の normality は probe/read/output を含む全 supported state に及ぶ。merge の `original_normal` は u が good type を含む全 supported state で g に等しいという明示条件を受ける一般補題。最終 good/bad table を定義するモジュールはこの条件を実際に示さなければならず、generic merge の宣言だけで good normality が自動的に完成したとは扱わない。

正確率を持たない形式上の型プロファイルに同じ利得表を課す主張ではない。これは原稿の弱化ではなく、原稿の supported-state 条件そのものである。

## 6. 質量と二重計上

単一 actuator の W_k は `1+a_kρ_k+varpi'_k`。基底 API の dummy output ρ_k も a_kρ_k に含む。原状態と output state の像は単射・非交差で、actual prior の全和1から、残余質量は厳密に a_kρ_k/W_k。`W_k*residualMass<τ_k` が実状態の和として成立する。

merge の全原 atom は `Σ k, E_k.State` からの pushforward。異なる成分の全 original state は同じ merged state に当たるが、その場合は prior を加算する。helper を含む state は私有 k タグで他成分と衝突しない。従って出力状態の prior は単純に q_k 倍、元状態は全 k の確率の和になる。

raw 重み θ は確率ベクトルで、正規化後の component 重みは

`q_k = θ_k W_k / Z`, `Z = Σ_k θ_k W_k`。

この W_k の因子を含むことが重要である。component 内の元 prior が p(o)/W_k なら、merged 元 prior は `(Σθ_k)p(o)/Z = p(o)/Z`。元 p は一回だけ数えられる。

所望の physical raw output mass が varpi_k なら、component には `varpi'_k=varpi_k/θ_k` を指定する。これにより merged 出力 block の質量は varpi_k/Z になり、`Z=1+Σθ_k a_kρ_k+Σvarpi_k`。Normalization の最終宣言はこの式を述べている。単に normalized component prior を θ_k で混ぜる式とは違い、原 p の二重計上や誤った出力比率は生じない。

## 7. 精度・型数・ideal score の順序

単一 actuator は固定された連続目標と α,τ,varpi を入力に取る。γ と Θ、全 CDF forest、probe Q、最後にρを選ぶ。実コードでは γ,Θ の数値選択を先に行うが、Θ は finite circuit や Q の誤差に影響しないため、原稿と必要な依存順序は同じ。forest を固定してから共通 Q を選び、すべての有限状態数が確定してからρを決める。σ はその後に全称量化される。

helper 型数は精度に依存して増えてよい。定理は各 E の有限性を証明し、I と A_i は固定する。原タイプ O_i も固定し、単射に埋め込む。全精度に共通の helper 型数や helper payoff の上限を暗に仮定していない。

`FeedbackIdealScores.generic_fixed_extension_ideal_scores` は g, genericity, reference actions を入力に取り、κ₀,C,V,L を **N より先に**選ぶ。N,ν,η,s が固定された後、good corrections r と bad scalar targets q、有限スケール M を選ぶ。actuator の α,τ はこの宣言の入力に存在せず、M を後から actuator 精度に依存させる順序ではない。

ideal score は good type で `P_i(t)[G_i q + λG_i r]`。これは正因子 `P_i(t)(1+λ)` を corrected-belief payoff に掛けたもの。bad type では `P_i(t)[w_a-w_ref]`。前者は正 scaling、後者は正 scaling と全 action 共通の平行移動なので、両方とも**全同点を含む** maximizer 集合を保存する。

中間補題 `idealScores_max_iff` は correction の hmax を、`choose_corrections` は existence の hex を明示的に受ける。しかし最終 `generic_fixed_extension_ideal_scores` はそれらを入力に取らず、実 generic correction theorem から供給する。bad M,q も固定 compact strategy 空間上の連続 feedback から選び、`2M(q_a-1/2)=w_a-w_ref` を実証している。hard assumption を最終 structure や typeclass に隠した形は見当たらない。

## 8. 範囲上の注意と未完部分

以下は監査した定理の誤りではないが、最終報告で混同してはならない。

1. Actuator は相異なる既存 R,C と、それぞれの相異なる high/low 行動を明示的に要求する。一人・空プレーヤーの分岐をこの定理では扱わない。
2. Generic merge は `DiscreteProb K` と全 q_k>0 を要求するため、空の component family には直接適用できない。output block が全く不要な場合は元の有限ゲームを使うなどの別分岐が必要。
3. IdealScores の最終 theorem は actual `GoodTypes.goodSet`、s>0、κ=s+2η>0 の範囲。原稿の任意の指定 good sets や κ=0 の全分岐を、この宣言単独で網羅したとは主張しない。正 s の主定理用近似列にはこの範囲が使える。
4. 各 component target の time-agent strategy への座標変換、全 good/bad blocks の同時 family、最終 u の具体的 normality、実 numerator の ideal score への一様誤差は、現在進行中の family/merged-payoff 接続の対象。generic lemma のパラメータを、その実構成で供給した最終宣言まで追う必要がある。

現時点で即時の数学的修正が必要な箇所は発見していない。通常の有限和・補集合の省略、0利得 component を用いた別実装、明示した未統合範囲、Lean の finite-instance 照合障害は区別した。

## 実行記録

代表的な最終宣言を同じ import 環境から再読込し、`#print axioms` を実行した記録は `logs/actuator-semantic-audit.log`。この機械的確認は意味監査の代替としては用いていない。意味の判定は上記の定義・量化順序・状態写像・利得式を通常の数学へ戻して行った。
