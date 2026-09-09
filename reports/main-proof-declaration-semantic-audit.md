# 主定理・系の最終宣言の意味監査 — 最終宣言の独立実行確認済み

**状態:** 確定した `MainProof.lean` の宣言・proof body・依存定義の意味監査に加え、既存の成果物を `import KM.MainProof` して最終宣言を独立に実行確認した。`checks/MainProofIndependentAudit.lean` は Lean 4.24.0 で終了コード 0。主定理・系・二人以上の主構成・同じ例外集合の零性は、いずれも再帰的公理依存が `[propext, Classical.choice, Quot.sound]` のみである。さらに主定理・系・零性について、仮定と結論を明示的に展開した別の証明も同じ検査で受理された。依存先を含む再 build は重複実行していない。

対象の `MainProof.lean` SHA-256 は `c0640136d8d9552e0dcd3443965c8e2694ddcbcfb5d96468f511b137b125e4e1`。定義の読み戻し先は `Targets.lean`, `Corollary.lean`, `Model.lean`, `ExceptionalSet.lean`, `Genericity.lean`, `SubsingletonPlayers.lean`。最新原稿 `260908main5.tex` の 68–140 行と例外集合 981–1007 行を直接確認した。原稿は変更していない。

## 通常の数学へ戻した主定理

`KM.mainTheoremStatement_proved`（53 行）の宣言を展開すると、次の内容になる。

有限プレーヤー集合 I と各プレーヤーの有限行動集合 A_i を固定し、全 i で |A_i|≥2 とする。原稿の明示的な例外集合 Z に属さない任意の実利得ゲーム g に対して、任意の ε>0 と ρ>0 ごとに、一つの finite elaboration E が存在して、以下を満たす。

- 元と同じプレーヤー集合・同じ行動集合を持ち、各プレーヤーの型集合が有限である。
- 共通 prior は確率分布で、全型の周辺確率が正。利得表はこの E の内部で有界である。
- normal type とは、その型を含む全正確率状態で、全 full action profile に対して利得表が g と厳密に一致する型である。全プレーヤーの型が normal である event の確率は 1−ε 以上。
- E の実 BNE は少なくとも一つ存在する。
- E の**全 BNE の全組**について、全状態にわたる ex ante action law の TV 距離の上限が ρ 未満である。

ここで各 BNE の law は

\[
\mu_\sigma(a)=\sum_{t\in T}P(t)\prod_{i\in I}\sigma_i(a_i\mid t_i)
\]

であり、original state だけの law や helper を無視した law ではない。TV は半分の ℓ¹ 距離。`Elaboration.outcomeDiameter` はこの全 BNE outcome 距離集合の `sSup` そのものを表す。

原稿 112–118 行の量化順序と結論に対応する。追加の BNE 非空性を明示的に返す点は、原稿 104 行で保証された非空性を Lean の結論に含めたものである。空の BNE 集合の上限による自明化を許していない。一つの E が全組に対して働き、E を均衡の組ごとに変える結論ではない。均衡そのものの一意性や outcome の厳密な一意性は主張しない。

## 任意の有限人数と action 仮定

`outcome_determinacy`（17 行）単独には `[Nontrivial I]` があり、少なくとも二人の枝を扱う。各 action 型の Nontrivial 性と high/low action は、唯一の実 action 仮定 `PaperActionHypothesis := ∀i,2≤card(A_i)` から証明している。新しい戦略プレーヤーを追加する仮定や二人ゲームへの限定はない。

`mainTheoremStatement_proved` は `subsingleton_or_nontrivial I` で場合分けする。少なくとも二人なら上記構成、一人以下なら `SubsingletonPlayers.mainTheoremStatement_subsingleton` の実 complete-information game を用いる。後者は任意の subsingleton 型 I を直接扱い、I を Unit と未証明に同一視しない。一人では純粋 payoff tie の除外から唯一の最大化行動を得る。空集合もその枝で扱い、空の action profile が唯一である。したがって最終主定理は全有限 I を覆う。

各プレーヤーの action cardinal ≥2 は原稿 69 行の全編を通じた仮定と同じである。singleton action のプレーヤーを持つゲームまでの一般化は宣言しない。空 I の場合にはこの全称仮定が空虚になるが、結論は実際の complete-information E と非空 BNE によって処理する。

## 例外集合 Z の一致

`Targets.exceptionalGames`（29 行）は任意の別の null set を選ぶ存在記号ではない。各プレーヤーの `gameMatrix` に対する pureTieSet と local exceptionalSet の union を固定している。

各 matrix の行数は |A_i|、列数は |A_-i|。列は**全 opponent action profile**であり、opponent marginal だけの短いベクトルではない。元の任意有限 action 型は有限全単射により列挙される。

local row list は、全座標行、a<b の payoff 差分行、ones 行。`RowSelection` は k_i 個の相異なる **row label** の選択であり、数値的に一致する行を label ごと同一視しない。矩形 row list から k_i×k_i determinant を取る。`determinantPolynomial s ≠ 0` を満たすものだけを残す条件が定義に明記され、恒等ゼロ determinant の zero set を含めない。

Lean は選択した行集合の全順序を許すが、並べ替えで determinant が符号だけ変わることと、非零 polynomial 条件が保存されることを証明している。zero set の union は変わらない。pure unilateral tie は `g_i(a_i,c)=g_i(b_i,c), a_i≠b_i` を別に含め、他プレーヤーの payoff 座標は自由なままである。原稿 995–1006 行と同じ Z であり、追加の genericity 除外を最終署名に足していない。

この Z の全 payoff 空間での Lebesgue 零性は別の `KM.exceptionalGames_null` に述べられる。主定理の最終宣言はその同じ Z の外側に対する命題であり、零性を新たな入力として要求しない。今回の独立検査ではこの宣言の `#print` と `#print axioms` に加え、`volume (exceptionalGames (I := I) (A := A)) = 0` を結論とする検査用定理を実際に証明し、同じ Z であることを Lean 上でも確認した。

## Proof body に現れるデータと実行確認

現在の body は generic game g から `generic_fixed_extension_ideal_scores` を呼び、κ₀,C,V,L を ε,ρ より先に選ぶ。その**同じ** V,L,C で `choose_main_parameters` を呼び、s,η,ν,N を選ぶ。固定 N の同じ ideal-score 構成から r,M,q、連続性、確率性、全 ties を含む最大化集合の同一性、bad payoff encoding を取り出す。

`exists_noise_feedback_realization` から actual E_l、original embedding、全 added ratio Λ_l、内部質量 τ_l、誤差 err_l、正常性・prior・全 BNE numerator 近似を取り出し、`actual_time_agent_completion_from_uniform_numerators` に渡す設計である。最後はそこで選ぶ**同じ l** の E_l、finite、ε-elaboration、BNE 存在、strict diameter を返す。

最終 theorem signature には V、PDE の存在や正則性、実現命題、normality、mass、happrox、hmax などの条件は残っていない。これらを内部で実際に供給する body が受理され、独立検査でも最終定理を用いた証明が成功した。検査用 `KM.IndependentMainAudit.main_expanded` は、同じ有限 E の全 BNE 組の実 `outcomeMass` に対する `sSup` の strict bound を明記している。`OutcomeDeterminacy` という略記の内容を弱い命題に取り違えていない。最終宣言とこの展開後の宣言の両方について、追加公理・`sorryAx` への依存は出力されていない。

## 通常の数学へ戻した系と countable robustness

`KM.corollaryStatement_proved`（61 行）は、同じ action 仮定と同じ g∉Z の下で

\[
\text{KMRobust}(g,a)\land\text{KMRobust}(g,b)\Longrightarrow a=b
\]

を述べる。robust pure profile の存在は主張せず、「高々一つ」である。

`KMRobust`（Corollary 53 行）の定義は、任意の δ>0 ごとに εbar>0 が存在し、全 `0<ε≤εbar` と全 ε-elaboration E に対し、`μ_σ(a)≥1−δ` を満たす BNE σ が存在する、というもの。E の量化には `IsFinite` 条件がなく、`Elaboration` が許す**全 countable type space**を含む。型の正周辺と bounded payoff は各 E の構造条件であり、εbar は E に依存しない。BNE は E に依存してよい。原稿 127–131 行に一致する。

`Elaboration.payoff_bounded` は全 player を含む一つの内部 bound を返すが、有限 I では各 player ごとの boundedness と同値であることも証明済みの宣言がある。各 elaboration 全体で共通の bound を要求していない。countable な期待値の `tsum` は絶対可算和性を証明しており、未定義和の既定値を使って BNE を変える定義ではない。

系の body は主定理からの既存 implication を使う。δ=1/4、二つの正 threshold の最小値 ε、ρ=1/2 を選び、一つの finite E を得る。robustness の量化は全 countable E を含むので、この finite E に両 robust profile を適用できる。その同じ E の二つの BNE law の指定座標差は少なくとも1/2となり、全 BNE diameter<1/2 と矛盾する。これは原稿 138–139 行の議論である。系を有限 elaboration に限定した弱い robustness へ読み替えてはいない。

原稿 139 行末の `Theorem~\ref{thm:main}` は系自身への参照になっている。Lean の論理は、その直前で適用した `thm:outcome_determinacy` に対する矛盾として実装している。これは参照ラベルの誤記を解消したもので、系の数学的な内容を変えるものではない。

## この監査の結論

現行最終宣言の仮定・結論は、原稿の主定理と系の内容を弱めていない。exact Z、全有限人数、各 action cardinal≥2、同じ finite E の全 BNE、全状態の outcome、非空 BNE、countable robustness を確認した。意味上の不整合は見つからなかった。

**この範囲の独立実行確認は完了した。** 確定済み成果物を読み込む検査と、展開した目標への適用が成功し、最終 4 宣言と検査用 3 宣言はすべて標準 3 公理のみである。主定理に不要な、一般非 compact 初期値の古典解正則性・一般 filtered space 上の確率過程などの拡張まで検証したとの主張はしない。これらは主定理の追加仮定として残っているのではなく、最終証明が必要な特殊形を内部で実証しているため不要な別の一般化である。

## 独立検査の再現記録

使用コマンドはプロジェクト直下で `.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean checks/MainProofIndependentAudit.lean`。終了コードは 0。出力は `logs/main-proof-independent-audit.log` に保存した。144–147 行が最終 4 宣言、183–185 行が展開後の 3 宣言の公理出力である。

| 対象 | SHA-256 |
| --- | --- |
| `KM/MainProof.lean` | `c0640136d8d9552e0dcd3443965c8e2694ddcbcfb5d96468f511b137b125e4e1` |
| `.lake/build/lib/lean/KM/MainProof.olean` | `1c781d38967d4aba56f4d293e59b2543c73bc440fec6e4f8ca8e795b9031d91e` |
| `checks/MainProofIndependentAudit.lean` | `7978cb4aeedf799d5357ab3678a773bb8800221703b3db3a85dabac1d7bbd259` |
| `logs/main-proof-independent-audit.log` | `fa0b0672195794274de6ec855b9c73002884050dd2bbab61824cf34d5a698da4` |

`#print` した最終宣言は、`KM.outcome_determinacy`、`KM.mainTheoremStatement_proved`、`KM.corollaryStatement_proved`、`KM.exceptionalGames_null`。併せて `MainTheoremStatement`、`OutcomeDeterminacy`、`CorollaryStatement`、`KMRobust`、`Elaboration.IsNormal`、`IsEpsilonElaboration`、`outcomeMass`、`outcomeDiameter` の定義を出力した。この実行記録と原稿の数学的読み戻しを区別した上で、両者の対応を確認している。
