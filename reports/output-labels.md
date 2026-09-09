# 共通output labelと誤差評価

対象は `lem:actuator` Step 4（原稿1399–1425行）と多人数版の相関output（1529–1539行）。`KM/OutputLabels.lean`, `KM/LabelCounting.lean`, `KM/QuantileLabels.lean` を作成・実行した。

`clean_label_score` は有限列c₀,…,c_kとflag D_l=1_{p≤l}に対し、score

\[
1_{a=c_k}+\sum_{l=0}^{k-1}D_l(1_{a=c_l}-1_{a=c_{l+1}})
=1_{a=c_p}
\]

を示す。有限列は自然数列の有限prefixとして表現し、prefix外の値を使わない。c_lの成分に重複があっても仮定を加えていない。この点は全相手行動profileを列挙したとき、単独の相手hについて(c_l)_hが何度も現れるために必要である。

`mixedBR_indicator_forces_pure` は任意の有限確率ベクトルがこのscoreへの混合最適反応なら、c_pへのpoint massであることを証明する。`clean_label_joint_law` は**同じpと同じD**を全相手が共有し、各相手にこのscoreを与えると、固定labelでの全相手の行動分布が同じ完全profile c_pへのpoint massになることを示す。各相手が別々のpを選ぶ結果ではない。

`labelMixture` は、各label内で全相手の混合行動を積にし、その後に共通label分布で平均する。各labelの確率性とその混合の確率性を証明した。target joint distributionに独立性の仮定は課していない。`label_mixture_tv_le_bad_mass` は、clean labelで二つの条件付き確率lawが一致するなら、その混合のTV距離はbad labelの全質量以下である。bad labelのlawは任意の確率分布として扱う。この評価は、原稿で許された任意のproduct lawを含む、より広い範囲で有効である。

`nearby_grid_count` は|u_m−F|≤γに入るmidpoint grid点の数を2γΘ+1以下に抑える。有限整数集合の最小値・最大値を使い、その間に入る整数の個数を厳密に数えた。`unclean_fraction_paper_bound` は全k個の累積境界についてunion boundを取り、unclean labelの割合を

\[
2k\gamma+\frac{2k}{\Theta}
\]

以下に抑える（実際には2項目の係数1でも成立することを別宣言で証明）。

`quantileIndex` は真の累積確率がmidpointを初めて厳密に超える最小indexとして構成する。`quantileLaw` はこれらindexの一様label混合であり、非負性と総和1を証明した。`quantileLaw_cumulative` が経験累積確率の正確な式を与える。既証明のprobe評価を用いて、累積誤差≤1/Θを得た。さらに隣接累積差の望ましい打消しを明示し、k+1個の行動に対するTV誤差≤k/Θを `quantileLaw_tv_error` で証明した。

**範囲上の注意：** 原稿1421行のより鋭い中間評価「累積誤差≤1/(2Θ)」は現在の宣言では形式化していない。証明した累積誤差≤1/Θでも、原稿が最終的に使用するTV誤差≤k/Θはそのまま導ける。原稿の中間評価全体を検証済みとは扱わない。

`correct_clean_flag` と `clean_flags_are_quantile` は、近似累積値の誤差≤γ、flagの通常の二値BR条件、clean条件から、真のquantile index pに対応するstep flag D_l=1_{p≤l}を導く。同順位を都合よく解消する仮定はない。cleanでないlabelではpurityを結論しない。

`output_label_error_bound` は、clean labelのlawが真のquantile point massであるという明示の入力から、その他のlabelでの任意の混合を許したまま

\[
\|\mu-r\|_{TV}\le2k\gamma+\frac{3k}{\Theta}
\]

を証明する。k=\bar{k}−1と置けば原稿 `eq:output_label_error` の定数である。clean-law入力に対応する局所インセンティブ計算は上記宣言で証明済みだが、これらをstate・type・payoffを持つ一つのactual elaborationに配置する全actuator構成は未実装である。したがって `lem:actuator` 全体の完全検証とは区別する。

3モジュールを `lake build` で実行しすべて成功。主要宣言の公理依存は `[propext, Classical.choice, Quot.sound]` のみ。ログは `logs/output-labels-build.log`, `logs/label-counting-build.log`, `logs/quantile-labels-build.log`。
