# 二段階の正規化と残余質量の代数

`KM.QuantileActuatorMassAlgebra` で、有限回路部分と共通 output label 部分を続けて正規化する際の代数を実証した。原稿の raw original mass を1に保つ仕上げに使う補助結果であり、状態配置自体をこのファイルで構成したものではない。

a,b を有限状態数、ρ>0 を共通内部状態質量、varpi>0 を指定 output 質量とし、

`W0=1+(a+1)ρ, r=ρ/W0, v=varpi/W0, Z=1+b r+v`

と置くと、`W0 Z=1+(a+1+b)ρ+varpi` を証明する。W0,Z,結合分母はいずれも正である。元状態の `(p/W0)/Z`、各 output label の `(v/Θ)/Z`、output 全体の `v/Z` は、それぞれ p、varpi/Θ、varpi を同じ結合分母で割った値に一致する。

任意 τ>0 に対し `ρ=τ/[2((a+1+b)+1)]` を明示的に選び、ρ>0 と `(a+1+b)ρ<τ` を証明した。有限の状態数を確定してから内部質量を選ぶ順序を保持する。varpi を τ と共に消えると仮定していない。

実行は `lake build KM.QuantileActuatorMassAlgebra`、ログ `logs/quantile-actuator-mass-algebra-build.log`、7351 jobs、終了コード0。主要宣言の依存は `propext, Classical.choice, Quot.sound` のみ。原稿変更なし、`sorry`・`admit`・独自 `axiom` なし。実際の elaboration の prior がこれらの式に等しいことは、具体構成担当の接続対象である。
