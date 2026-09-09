# Probeの局所誤差評価

`KM/Probe.lean` の `probe_average_error` は `lem:actuator` Step 2（原稿1371–1381行）に対応する。Q≥1、入力x∈[0,1]、各n∈{0,…,Q−1}の閾値u_n=(n+1/2)/Qに対し、二値混合z_nが利得差x−u_nに最適反応するなら、

\[
\left|\frac1Q\sum_{n=0}^{Q-1}z_n-x\right|\le\frac1Q
\]

を証明した。各z_n∈[0,1]は最適反応条件から得られ、x=u_nの場合にz_nを一意に固定する仮定はない。したがって同順位での**すべての許容混合**に一様な誤差評価である。xは単なる[0,1]内の実数として扱い、受取人自身の元の戦略座標であることを排除していない。

証明ではk=⌊Qx⌋を選ぶ。n<kではz_n=1、n>kではz_n=0が最適反応から強制される。n=kについては[0,1]内の任意の混合を許したまま、k≤∑z_n≤k+1を導く。k≤Qx<k+1と合わせ、絶対誤差を1以下に抑えてQで割る。x=0,1、Q=1を含む。

これは原稿の局所probe評価の証明であり、probe stateの共通事前や元の正常タイプの利得表を含むelaboration全体はまだ構成していない。`lem:actuator` 全体の完全検証ではない。

`lake build KM.Probe` を実行し成功（exit 0）。`#print axioms probe_average_error` の結果は `[propext, Classical.choice, Quot.sound]` のみ。ログは `logs/probe-build.log`。
