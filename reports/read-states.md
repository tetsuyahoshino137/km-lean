# read状態の期待利得計算

`KM/ReadStates.lean` は原稿 `lem:actuator` Step 1（1349–1357行）のread状態を、実際の `Elaboration.payoffAtState` と総分子へ接続する計算を形式化する。任意の有限プレーヤー集合を扱う。

`independentAction_expectation_coordinate` は、有限積分布と任意の一座標関数fについて

\[
\sum_{a\in\prod_k A_k}\left(\prod_k p_k(a_k)\right)f(a_j)
=\sum_{b\in A_j}p_j(b)f(b)
\]

を証明する。指定座標以外の行動分布は任意であり、それぞれの確率の総和が1となることを積和の交換で使う。二人だけの恒等式ではない。

`payoffAtState_affine_read` は、受取人iと情報源jが異なり、固定状態tでhighとlowの利得差が、すべての相手行動プロファイルについて

\[
 c\,\mathbf1_{\{a_j=b\}}+d
\]

に等しいなら、元のゲームの期待利得差が厳密に

\[
 c\,\sigma_j(b\mid t_j)+d
\]

となることを証明する。相手行動の積に受取人自身の混合は含まれない。第三プレーヤー以降のfillerを含め、その他の相手は任意に混合できる。条件付き状態内で独立なbehavioral randomizationの積を計算しており、共通事前による状態間の相関を独立性に置換していない。

`expectedPayoffNumerator_sub_eq` は、elaboration内部の有界利得から既に証明した絶対収束を使い、highとlowの総分子の差を、全状態についての期待利得差の和へ移す。`expectedPayoffNumerator_affine_reads` は上の計算をこの和へ持ち上げる。これらは可算タイプ集合の元の定義にも適用される。

`expectedPayoffNumerator_active_sum` は、受取人タイプが現れるpassive状態でhighとlowの利得が等しい場合、総分子の差が有限のactive状態の寄与だけからなることを証明する。passive状態の質量に小ささや0を要求しない。受取人タイプが現れない状態には利得差の条件を要求しない。`expectedPayoffNumerator_single_read` は、一つのread状態t₀の寄与を `p(t₀)(cσ_j(b|t₀j)+d)` として取り出す。

正の状態質量で割る議論について、2つの量を区別している。

- `expectedPayoffNumerator_scaled_read`：正規化済み共通事前の確率p(t₀)>0で利得係数を割ると、総分子の差は厳密に `cσ_j(b|t₀j)+d`。
- `expectedPayoffNumerator_scaled_read_of_unnormalized_mass`：原稿のように正規化前の重みε′で係数を割り、総重みがWで `p(t₀)=ε′/W` なら、実際の総分子の差は `(cσ_j(b|t₀j)+d)/W`。

後者の正の共通係数1/Wは `HelperIncentives` の正スケール同値で消去できる。「条件付き分母を除いた分子」と「正規化前の状態重みを使う分子」を同じ数と見なしていない。原稿のインセンティブは両者で同じであり、この区別による数学的修正は不要である。

このファイルの定理は明示されたstate payoff式からの恒等式であり、必要な状態・タイプ・事前分布を生成する完全なactuator構成ではない。fresh helperを衝突なく配置する観測構造、各normal typeの全行動に対する元利得の保存、active/passive表からunused行動の厳密劣位を導く計算、質量の一様評価は別の接続作業として残る。一般人数についての周辺期待値計算を閉じたことを、実装命題全体の完証とはしない。

`lake build KM.ReadStates` を実際に実行し成功（exit 0）。上記のstate期待値、全分子、有限active和、正規化済み・前の両scaling定理の再帰的公理依存はすべて `[propext, Classical.choice, Quot.sound]` のみ。記録: `logs/read-states-build.log`。
