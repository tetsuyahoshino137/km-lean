# 有限elaborationのBNE存在

原稿104行の「すべての有限elaborationにはBNEが存在する」を、実際の `Elaboration` と `IsBNE` について `KM/FiniteBNE.lean` に形式化し、実行した。

`strategyEquivSimplexes` はモデルのbehavioral strategyと、既存の全player-type座標 `(i,t_i)` 上の確率単体の積との明示的な全単射。数学的なプレーヤーを増やしたelaborationを構成するものではない。固定点問題の座標としてplayer-typeを使うだけで、結論のEは元のEそのものである。

`continuous_interim_from_simplexes` は、Eの固定した共通事前の下で、各タイプ・各純粋行動のinterim期待利得がこの単体積上で連続であることを証明する。有限state和、有限相手行動和、相手行動確率の有限積から直接導く。条件付き確率の分母は元のEの正の周辺確率であり、戦略を変えた際に事前や情報を作り直していない。

親担当の `FeedbackExistence.continuous_evaluation_equilibrium` は、Nashの連続改善写像と、固定バージョンに移植・実行検証されたBrouwer固定点定理から存在を示す。これを上記のactual interimベクトルに適用して、`bne_exists` がEのbehavioral strategy σと `E.IsBNE σ` を結論する。

`bne_exists_of_paper_actions` の仮定は、元の有限プレーヤー・行動集合、Eが原稿のelaborationであること、Eのタイプ集合の有限性、および本文の全iに対する|Ai|≥2のみ。行動集合の非空性はこの行動数条件から導く。BNEの存在、固定点の存在、連続性を追加の未証明仮定として要求していない。

`lake build KM.FiniteBNE` は成功。`#print axioms bne_exists` と `#print axioms bne_exists_of_paper_actions` はいずれも `[propext, Classical.choice, Quot.sound]` のみ。外部由来のBrouwerコードも未証明の公理として引用したのではなく、Leanで依存先を含めて検証した証明として使用している。外部コードの出所・版・移植差分の記録は親担当のvendor監査記録を参照。

この結果により、主定理のBNE非空性と実装列の各indexへのBNE補完について、一般の有限ゲームの均衡存在を未証明入力に残す必要がなくなった。ただしこれは選択されるelaborationのoutcome determinacyや実装命題(c)自体の証明ではない。

`KM/FiniteConstructionWithBNE.lean` の `finite_construction_with_bne` はこの存在定理を仕上げ部分へ適用したwrapperである。元の `finite_construction_conditional` は変更せず残し、各実装indexのBNE非空性を要求する `hne` 引数を除去した。実装列Eの有限性と本文の|Ai|≥2から各indexのBNEを証明し、必要な均衡列の補完へ渡している。実装列、制限写像、集積点条件、feedback equilibrium付近のoutcome制御、正常性と追加質量の評価など、未完部分の仮定は宣言に明示したままである。

改めて `lake build KM.FiniteBNE KM.FiniteConstructionWithBNE` を実行し成功（exit 0）。`finite_construction_with_bne` の再帰的公理依存も標準3つのみである。ただし、その数学的入力が証明されたという意味ではなく、上記の残存入力を伴う条件付き結果である。記録: `logs/finite-bne-build.log`。
