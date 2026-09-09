# 最終組立ての独立した意味監査

この監査は、別担当が作成した `KM/MainProof.lean`、`MainParameterSelection.lean`、`ActualNumeratorCompletion.lean`、`ActualCompletion.lean`、`FiniteConstruction.lean`、`Compactness.lean`、`SubsingletonPlayers.lean` の宣言と証明を読み、通常の数学へ戻したものである。私が作成した `FeedbackRealization` および元の `Model/Corollary` の自己確認とは区別する。ここでの意味監査は、親担当が別に実行する最終ビルド・推移的公理依存検査を代替しない。

対象は `thm:outcome_determinacy`（原稿 112–118 行）、Section 5（763–858 行）、任意有限人数への完結部分、および `thm:main` の系である。

`MainTheoremStatement` は、任意の有限 I と有限 A_i に対し、全 i で |A_i|≥2 を仮定し、行列式で定義された実際の exceptionalGames の外の任意の g について OutcomeDeterminacy g を要求する。`MainProof.mainTheoremStatement_proved` に残る入力はこれらだけである。補正分布、PDE 解、実装命題、均衡の存在を追加仮定・構造体フィールドとして要求しない。

`outcome_determinacy` は二人以上の有限プレーヤーの場合を扱う。まず g から補正半径、C、滑らかなコンパクト台を持つ実際の利得拡張 V と L を得る。任意 ε,ρ>0 に対して、`choose_main_parameters` は s,η>0 を選んで D(s+2η)<min(ε/4,ρ/16)、続いて ν>0 を選んで Kε_*<min(ε/4,ρ/16) とする。それらを固定した後に実際の PDE・有限ノイズ比較から N と共通中心分布を選ぶ。定数は K=1+n(m−1)、D=2nC、ε_*=nLν√d/s、m=max_i|A_i| のままである。N を決める段階に実装指数 l や回路精度の入力はない。

その固定 N で補正 r、悪いタイプの M,q、連続な理想分子 H とその厳密な max-set 同一視を構成する。次に実際の elaboration 列 E_l を構成して、prior、正常性、残余質量、全 BNE の分子近似を `ActualNumeratorCompletion` に渡す。これらは `hprior` 等の名前を持つが、主定理の外部入力ではなく、直前の構成定理の結論である。r の連続性・確率性と H の同順位を含む max-set 同一視も同様に構成の結論である。

固定 N のコンパクト性の使用は `SelectionLimitProperty` の完全な量化に対応する。任意の全添字の均衡選択と、任意の狭義単調な部分列に対して、制限の収束先が feedback equilibrium になる。開近傍から外れる均衡を選ぶ背理法では、`extend_subsequence_selection` が選ばれなかった添字を、そのゲームの BNE で実際に補う。結論は「十分大きなすべての l の、すべての BNE の制限」であり、ある一つの均衡列だけの結論ではない。任意の helper の混合を排除する条件も追加されない。

`ActualNumeratorCompletion` は元のタイプの単射と prior P/(1+Λ_l) から、実際の全状態上の outcome の残余項 χ を得る。χ≥0、総質量 Λ_l と、全分布 (μ_original+χ)/(1+Λ_l) の恒等式を利用する。Λ_l=0 の場合も TV 評価の対象である。固定補正下で Λ_l→0 とする仮定はなく、Tendsto を入力するのは τ_l と分子誤差 err_l だけである。

最後の `finite_construction_conditional` の使用では、すべての BNE の全 outcome に中心から 7ρ/16 未満という共通半径を得る。次に距離集合の上限について `csSup_le` を用い、outcomeDiameter≤7ρ/8 を先に証明し、その後 7ρ/8<ρ とする。距離集合は、実際の有限 BNE の存在から非空である。主定理の最終 witness はこの一つの E_l であり、全 BNE 対の上限そのものが ρ 未満となる。

プレーヤー集合が singleton の場合は pure payoff ties の除外から唯一の最大行動を導き、元の完全情報ゲーム自体を witness とする。`SubsingletonPlayers` は任意の singleton 型との同一視も証明し、空のプレーヤー集合も別の自明な場合として含める。主定理の全プレーヤーの |A_i|≥2 は維持され、一行動プレーヤーへの追加一般化はこの定理に混入していない。

系 `corollaryStatement_proved` は、同じ一つの E に対して二つの仮定上 robust な行動プロファイルを実現する均衡を得て、その距離の下界と共通直径の上界を矛盾させる。robustness の量化は可算タイプ空間の elaboration 全体のままであり、証明で使用する一つの E が有限であることと混同していない。原稿の系末尾の自己参照については、既報のとおり主定理への参照として扱う純粋な参照誤りであり、循環した数学的依存にはしていない。

この読み返しで、最終組立ての数学的な量化・選択順序・全 outcome・上限評価に不一致は見つからなかった。一般の実装命題や PDE 補題の全記述を検証したとする範囲拡大はせず、主定理に必要な特殊形を使用している。実行による最終判定とハッシュ・公理依存については、親担当の最終検証記録を参照する。
