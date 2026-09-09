# 実際のBNEと二値helperの接続

原稿 `lem:actuator` Step 1（1349–1367行）、とくに `eq:gate` と `eq:clipped_gate` に対応する論理的な接続を `KM/HelperIncentives.lean` に追加した。

`expectedPayoffNumerator σ i ti a` は、新しい利得評価ではなく、既存モデルの全状態にわたるinterim期待利得の分子 `∑' t, interimNumerator σ i ti a t` を指す略記である。`interimPayoff_le_iff_numerator_le` と厳密不等号版は、元のEのタイプ周辺確率が正であることから、条件付き期待利得を比較することとこの分子を比較することが同値であると証明する。

`bne_unused_action_zero` は、実際のEのBNEを任意に固定し、highとlow以外の行動の条件付き期待利得がlowより厳密に低いなら、それらの行動の混合確率が0であると示す。`low_probability_eq_one_sub_high` は、high≠lowとこの支持制限から、lowの確率が1−highの確率に等しいことを確率総和1より示す。

`bne_binary_best_response` はこれらを合わせ、highの確率pと、high−lowの利得分子dについて

\[
0\le p\le1,\qquad p>0\Rightarrow d\ge0,\qquad p<1\Rightarrow d\le0
\]

を導く。最適反応は元の `E.IsBNE` のタイプごとの条件を用いる。unused行動の仮定もすべて分子で述べる版が `bne_binary_best_response_of_numerator` である。

`bne_gate_output_eq_clip` は、任意の既存プレーヤーi,jとそのhelperタイプについて、unused行動の分子がlowより厳密に低く、high−lowの分子がそれぞれ

\[
c_R(\ell-z_C),\qquad c_C(y_R-1/2),\qquad c_R,c_C>0
\]

に等しいという明示的な利得式から、元のEのすべてのBNEにおける `z_C=clip(ℓ,0,1)` を導く。二値の無差別時の混合を選択したり排除したりしていない。ゲートのcontrollerについて一意な混合を要求していない。プレーヤー集合を増やした別のゲームへ置き換えてもいない。宣言自体ではiとjが異なるという条件さえ不要だが、原稿の状態による実現では異なるプレーヤーのhelperを配置する。

この結果は明示した利得式からの一般的な接続定理である。active状態でunused行動が−1、passive状態で全行動が0となる有限状態の配置からこれらの分子を計算する部分は、このファイルではまだ構成していない。そのため、unusedの厳密劣位と分子の2つの等式は**宣言に残る明示的な入力**であり、`lem:actuator` 全体の検証を意味しない。未証明の実装結果を定理名や構造体フィールドへ隠してはいない。

`lake build KM.HelperIncentives` を実際に実行して成功（exit 0）。`bne_binary_best_response`, `bne_binary_best_response_of_numerator`, `bne_gate_output_eq_clip` の再帰的公理依存はすべて `[propext, Classical.choice, Quot.sound]` のみ。実行記録は `logs/helper-incentives-build.log`。定理の明示入力も上記の通り点検した。
