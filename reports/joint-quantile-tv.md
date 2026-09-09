# 共通 output label による相関分布の TV 誤差

`KM.JointQuantileTV` を実装・ビルドした。原稿 `lem:actuator` Step 4、1421–1425行の `eq:output_label_error` と、`app:many_implementation` の correlated outputs（1529–1539行）に対応する数値・最適反応部分である。

`joint_quantile_tv_bound` の標的 r は有限の**結合**行動集合 `∏_j B_j` 上の任意の確率分布であり、独立性を要求しない。全単射 c:Fin(K+1)≃∏_j B_j でプロファイルを列挙する。同じ midpoint label m と同じ flags D_m を全相手 j が用い、各 j の混合 q_m,j が原稿の telescoping score に対する最適反応であるとする。累積確率への回路誤差が γ 以下、各 flag が誤差つき累積値と midpoint の差に対する二値最適反応なら、

`TV((1/Θ)∑_m ∏_j q_m,j, r) ≤ 2Kγ + 3K/Θ`

を証明した。TV は既存定義の半分の ℓ¹ 距離である。積は label ごとの結合分布の内部にあり、label による混合を取った後の結合分布は任意の相関を近似できる。

clean label では `clean_flags_are_quantile` と `clean_finite_joint_law` を接続し、全相手が同じ quantile profile のそれぞれの成分を純粋に選ぶ。unclean label では任意の許された混合を保持し、単にその label の総質量で TV を抑える。有限全単射による和の変数変換を証明し、Fin(K+1) 上の量を実際の結合行動集合上の量へ移した。K=0 の場合も含む。

`exists_joint_quantile_parameters` は任意 α>0 に対し、正 γ と正整数 Θ を選んで上界を α 未満にする。選択は K と α のみに依存し、標的 r、flags、helper の混合に依存しない。`exists_joint_quantile_precision` はこれらのパラメータを先に固定した後で、許されるすべての数値入力・flags・混合を量化する。

この補題の入力には近似した累積値、flag の二値最適反応、final player の score 最適反応が明示的に残る。これらを同じ実際の elaboration の任意 BNE から導く工程は、別担当の `QuantileExtension` との接続対象であり、本ファイル単独で一般 actuator 全体の完証とはしない。

実行：`lake build KM.JointQuantileTV`、ログ `logs/joint-quantile-tv-build.log`、7359 jobs、終了コード0。3主要宣言の公理依存は `propext, Classical.choice, Quot.sound` のみ。`sorry`、`admit`、独自 `axiom` はない。原稿を変更していない。
