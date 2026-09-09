# 自己入力probeと全ゲートの同一ゲーム内構成

最新版原稿 `260908main5.tex` の行1369–1381、`eq:input_transfer`（1378–1380）、任意人数実装1525–1527を精読した。参照ファイルは読取専用で変更していない。

最終importは `KM.ProbeNetworkInterfaces`。`KM.ProbeNetwork.exists_small_network` は、有限I、有限元タイプO_i・行動A_i、正元周辺を持つ元prior p、異なる既存二人R,C、各hostの異なる指定二行動、正整数Q、任意有限forward係数表N、recipient、指定最終node、varpi>0、τ>0について、同じIとAを持つactual有限ゲームEを実際に構成する。

同じEについて検証した結論は以下である。

- 全実元タイプの厳密normality。自己入力を測定するR元タイプも含め、支持状態で元利得gを保持する。
- 全タイプの正周辺、全利得の内部有界性、actual BNEの存在。
- 全actual BNEで全node値が `N.eval (inputVector σ)` に厳密一致する。未変更ゲームのBNEを仮定していない。
- 各R元タイプt・各行動b・各n< Qについて、C所有probeのhigh確率は、元確率x=σ_R(b|t)と閾値u_n=(n+1/2)/Qに対する `BinaryBestResponse` を満たす。
- 全BNE、全tieの混合について `|Q⁻¹ Σ_n z_n-x|≤1/Q`。元recipient自身の全行動座標も同じ結論に含まれる。
- 元priorのraw質量pを変更しない。単一正規化定数は `W=1+aρ+varpi`、aは全probe原子と全network read/internal原子の有限個数である。元状態prior=p/W、probe/read/internal各原子prior=ρ/W、outputprior=varpi/W。
- `auxiliary_prior` が全補助原子の実prior合計=aρ/Wを与え、存在定理は正ρを選んでaρ<τを保証する。係数0の余分なread/internal原子も省略せず計上する。
- `observation_injective` は元・probe・read・internal・outputをすべて含む一つの有限列挙について、全プレーヤーの観測profileが衝突しないことを証明する。

実装は、probe原子を含む有限seed priorを作り、その実タイプ集合に対して完成済みの任意人数networkを構築する。その後、seed probeとseed auxiliaryの利得だけを具体的な表で置換する。実元タイプと全fresh network nodeの利得は全状態で保持される。`ManyGatePayoffReplacement.replacement_every_bne_gate` は、このactual置換ゲーム自身のBNE条件からゲート式を証明する。

probeの利得は、同席するRが対応する実元タイプである唯一の測定状態だけで閾値scoreを持つ。networkで読まれる状態ではRはfresh controllerなのでprobe利得は0である。`probe_numerator` が全状態で計算した期待利得分子をhigh=(x-u_n)/W、low=0、unused=−ρ/Wと同定する。この計算では第三プレーヤーやfillerの混合を仮定せず、積確率の全和1で消去している。

原稿の一状態専用fillerに対し、seed auxiliaryは有限readグリッドで再度読まれることがある。その指定行動の利得はすべての自己タイプ状態で1、その他0であり、有限かつ有界である。fresh network fillerの表も有限である。今回の全probe・全gate証明は任意filler混合に一様であり、置換後Eについて全fillerの純粋commitmentを結論に含める補題は別途未接続である。この未接続は上記全BNEの読取・評価結論の仮定や欠落ではない。

原稿との分類：probeの閾値、全tieの平均誤差、任意小mass、元利得非干渉は通常の省略の形式化。seedを用いた同時配置と二段正規化後のWへの統合は別実装。担当範囲に新たな原稿の誤りは発見していない。Exprから係数表へのコンパイラ、共通quantile labelの相関出力、複数actuatorの同時合成、およびActuatorStatement全体は、この結果だけでは未完成である。

新規moduleは `PayoffReplacement`、`FiniteStatePayoffReplacement`、`ManyGatePayoffReplacement`、`ProbeSeed`、`ProbeNetworkConstruction`、`ProbeNetworkGates`、`ProbeNetworkStates`、`ProbeNetworkProbeExpectations`、`ProbeNetworkPriorExpectation`、`ProbeNetworkReading`、`ProbeNetworkMass`、`ProbeNetworkRealization`、`ProbeNetworkInterfaces`。Lean 4.24.0 / Mathlib v4.24.0で全moduleを実行コンパイル成功。最終存在定理、全BNE probe BinaryBR、平均誤差、全node評価、観測単射の再帰axiomsは `[propext, Classical.choice, Quot.sound]` のみ。sorry/admit/未証明axiomはない。
