# 実際の有限time-agent feedback問題

実装: `KM/TimeAgentFeedback.lean`。読み取り専用原稿 `260908main5.tex` 343–364、429–455、459–523、737–747行に対応する。

## 実証した構成と定理

有限プレイヤーI、各有限行動集合A_iに対して、座標D=Σ_i A_i、状態空間EuclideanSpace ℝ D、型Types=PrefixType D N、feedback座標Agent=Σ_i Types、戦略空間Strategy=各Agentの行動simplexの積を実際に定義した。commonPriorは既存のNoisePrior.priorであり、N>0について確率性・全型の正周辺を持つ。V、戦略、ν、ηはpriorの定義に現れない。

| 原稿行 | 宣言（namespace `KM.TimeAgentFeedback`） | 検証内容 |
|---|---|---|
| 343–364 | `commonPrior`, `commonPrior_probability`, `commonPrior_positive_marginal`, `Types`, `Agent`, `Strategy` | 実際の固定ノイズ/日時prior、全prefix型、有限積simplex戦略。 |
| 462–468 | `strategy_compact`, `strategyCompactSpace` | 実際の有限戦略空間のコンパクト性。 |
| 429–455、742 | `dateBlock`, `Z`, `dateBlock_simplex`, `Z_block_simplex` | Z_i=(1/N)Σ_k x_i(observe ω k)を定義し各経路で各blockがsimplexに入る。 |
| 463–468 | `terminalState`, `feedback` | X_N=Z+νW_N、w_i(t,x)(a)=prefixMean[V(X_N)(i,a)]−2ηx_i(t)(a)そのもの。 |
| 468 | `strategy_coordinate_continuous`, `dateBlock_continuous`, `Z_continuous`, `terminalState_continuous`, `prefixMean_continuous`, `feedback_continuous` | 任意の固定連続Vについて実際のwが戦略に連続。有限和の係数は固定priorに由来する。 |
| 483–523、有限feedback存在 | `IsFeedbackEquilibrium`, `feedback_equilibrium_exists`, `feedback_equilibrium_VI` | 各A_i非空ならwの全feedback coordinateでsupportMaxを満たす戦略が存在。既証明の連続Nash改善写像+Brouwerを実際のwへ適用。各simplexでのVIも導出。 |
| 429–455、737–747 | `outcomeLaw`, `outcomeDistribution`, `outcomeLaw_probability`, `outcomeLaw_continuous`, `outcomeLaw_tv_continuous` | actual priorでfull type profileごとの独立行動積を平均したμ_N,x。確率性、戦略に関する連続性、および2戦略間のTVの連続性。 |
| 742–747 | `outcomeLaw_eq_path_average`, `outcomeLaw_eq_model_mixture` | μ_N,x=Σ_ω p(ω)∏_i Z_i(x,ω)と、Model.independentAction/DiscreteProb.mixtureによる分布の一致。共有pathに関する期待値は積の外側に保持。 |

## 範囲の区別

ここで存在を証明したものは、候補戦略で決まる評価ベクトルを各比較で固定する **feedback均衡** である。実装先elaborationのBNEに変換するrealization theorem、PDE比較、feedback均衡間の漸近的diameter boundはこのモジュールでは証明していない。wは自身の戦略座標にも依存し得るため、feedback存在をそのまま通常の有限Bayesian gameの存在と呼び替えていない。

連続性は原稿468行の必要部分を実証した。元のsmooth Vから戦略に関するsmoothnessを証明する定理は追加していない。hN>0、各A_i非空、Continuous Vは明示された構造/データの条件であり、存在自体やprior恒等式を入力とする仮定ではない。

数学的誤りはこの対象範囲で見つかっていない。数学的省略としての有限feedback存在への適用と各有限和の連続性を補充した。実装ではgeneric DとΣ_i A_iで使われるDecidableEqが異なると有限関数空間のFintype正規化が極端に重くなった。CoordinateにClassical.decEqの固有名local instanceを明示し、既存定理と整合させて解消した。これは数学的仮定の追加ではない。

検証:

```
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.TimeAgentFeedback
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/time_agent_feedback_audit.lean
```

全18 theoremを監査。`logs/time_agent_feedback_build.log` と `logs/time_agent_feedback_axioms.log` に記録。追加数学公理・sorryAxなし。依存は標準基礎公理propext、Classical.choice、Quot.soundの部分集合のみ。
