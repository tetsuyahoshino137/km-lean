# 固定 noise/date experiment からの prefix-type prior

唯一の数学的基準は読み取り専用の `paper/260908main5.tex`。対象は 343–364 行の固定情報構造と 429–455 行の prior identity。元ファイルは変更していない。

## 実際に構成したもの

`KM/NoisePrior.lean` の `KM.NoisePrior.prior` は、strategy から独立した実際の `DiscreteProb` オブジェクトである。

1. finite coordinate set D と N を固定し、full path を `Fin N → D → Bool` とする。Bool は ±1 の符号を符号化する。
2. `pathPrior` は全 path 上の一様確率。`pathPrior_fair_bit_factorization` は各 time/coordinate の 1/2 の積がこの path pmf に一致することを証明する。
3. finite player set I の各 player が独立に一様 `Fin N` date を選ぶ。`experimentWeight` は path pmf と各 date weight の積として定義され、`experimentPrior` の確率性を証明する。
4. type は `Σ k : Fin N, Fin k.val → D → Bool`、すなわち date とその長さの prefix。`observe` と `observeProfile` は full experiment からこの情報のみを取り出す。
5. `prior` は experiment prior を `observeProfile` で pushforward したもの。`pushMass` は各 type profile の fiber 上の有限和であり、到達不能な profile には実際に質量 0 を与える。

この構成は元の有限 player 集合 I を変えず、player-type を新しい strategic player に置き換えていない。

## 正周辺と条件付き分布

すべての prefix は、未観測部分を false で補完する full path を持つ（`observe_reachable`）。すべての full path とすべての date vector は正確率であるため、**採用したすべての type の周辺確率が正**になることを `prior_positive_marginal` で証明した。null types を仮定により除外したのではなく、全 prefix を採用して正性を導いている。

さらに `prior_marginal_eq_prefixMass` で

```text
P_N(t_i) = (1/N) × pathPrior(observed prefix event)
```

を実際の有限和から導出した。`prefixEvent_positive` により右辺の prefix mass も正である。原稿 360 行の閉じた数値表記 `N^(-1) 2^(-d k)` への prefix-fiber cardinality の計算は、このファイルでは追加していない。これは正周辺や以下の条件付き identity を仮定に置き換えたものではなく、それらは数値 cardinality 公式なしに証明済みである。

`conditional_opponent_product_identity` は、実際の P_N において own type で条件づけた opponent-coordinate の積の期待値が

```text
E[ ∏_(j≠i) Z_j | observed prefix ]
```

に一致することを証明する。`Z_j` は各 path 上の uniform date-average。own date 由来の 1/N が numerator と marginal に共通して現れ、それを正値で割って消去する。`opponentProduct` は own factor を 1 とした I 全体の積として表現し、任意有限人数に対応する。

conditional mean は finite prefix event 上の「重み付き有限和 / 正の event mass」として定義する。一般の測度論的 conditional expectation/filtration ライブラリとの同値付けは別義務だが、この有限情報構造の条件付き分布として必要な商の恒等式を仮定したものではない。

## 原稿対応

| 原稿行 | 定義・定理 | 内容 |
|---|---|---|
| 343–345 | `NoisePath`, `pathPrior`, `pathPrior_fair_bit_factorization` | fixed finite fair-bit noise experiment |
| 354 | `dateWeight`, `experimentWeight_probability`, `experimentPrior` | 共通 noise と独立な player dates の product prior |
| 355–359 | `PrefixType`, `observe`, `observeProfile`, `observe_reachable` | date/prefix types と全 type の到達可能性 |
| 360 | `pushMass`, `pushforward`, `prior`, `prior_probability` | 実際の pushforward と probability identities |
| 360 | `prior_positive_marginal`, `prior_marginal_eq_prefixMass`, `prior_zero_of_unreachable` | 全 type 正周辺、date/prefix factorization、inconsistent profile の零質量 |
| 360、444 | `conditional_date_sum`, `prior_conditional_numerator` | own prefix で条件づけても opponent dates を一様に積分できる |
| 429–444、918 | `conditional_opponent_product_identity` | actual type prior の条件付き opponent product identity |
| 445–453 | `prefixConditionalMean_sum` | finite payoff/action sum の線形性 |
| 435–455 | `prior_expectation`, `prior_joint_action_identity` | actual P_N の ex ante law は E[∏_i Z_i] |

`FiniteDates.independent_date_sum` と `FiniteDates.shared_path_date_identity` を実際の prior 計算に再利用した。これにより、以前は単なる有限和恒等式だった部分が、具体的な path/date experiment と P_N に接続している。

## 保持した依存関係と未検証範囲

共通 path の平均は product の外側で一度だけ行う。`E[∏ Z_j]` を `∏ E[Z_j]` に置き換える推論はない。type は date と prefix のみを含むため、strategy 評価 `x_i(observe ω k)` は観測 prefix のみに依存する。Markov 条件を追加していない。

343–353 行の符号 noise の平均・covariance・二次 moment、367–381 行の W/X recursion、測度論的な filtration/measurability、PDE/Taylor/Gaussian approximation はこのファイルの証明範囲外。feedback payoff の構成や、その BNE/feedback equilibrium の存在もここでは主張していない。

## 数学的誤り・省略・別証明・実装障害

- **数学的誤り:** 今回実証した有限情報構造・条件付き identity に矛盾は検出していない。
- **省略の展開:** pushforward の有限和、全 prefix の具体的 continuation、正周辺、own-date factor の消去を明示的に証明した。
- **別証明:** 原稿の周辺正性を厳密な fiber cardinality の計算ではなく、正質量の到達点を構成する方法で証明した。周辺の date/prefix factorization 自体も証明済みである。
- **実装障害:** dependent Sigma prefix の等式、有限和の eta 展開、異なる decidable instances による条件式の書換えを調整した。新たな数学仮定や証明穴で解決したものではない。

## 再実行

```text
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.NoisePrior
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/noise_prior_audit.lean
```

記録先は `logs/noise_prior_build.log` と `logs/noise_prior_axioms.log`。主要10定理の推移的公理依存を監査する。

2026-09-09 実行結果: build と監査は exit 0。主要10定理の依存は全て標準基礎 `[propext, Classical.choice, Quot.sound]` に含まれるものだけだった（`observe_reachable` は `Quot.sound` のみ）。担当ファイルに `sorry`、`admit`、ユーザー定義 `axiom` 宣言はない。
