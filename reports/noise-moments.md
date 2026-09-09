# 固定fair-bitノイズのモーメントと全prefix条件付き期待値

対象は読み取り専用原稿 `260908main5.tex` の 343–353、1670–1695 行。
`KM/NoiseMoments.lean` は `KM/NoisePrior.lean` の実際の有限経路分布を再利用する。ノイズのモーメント、tower identity、直交性を未証明の仮定として受け取る定理ではない。有限和の並べ替えと正の観測クラス質量から、これらを証明している。

## 原稿との対応

| 原稿行 | Lean宣言（namespace `KM.NoiseMoments`） | 検証内容 |
|---|---|---|
| 345、353 | `sign`, `increment`, `flipEquiv`, `increment_mean`, `increment_cross_moment` | 0始まりの `Fin N` の第kビットが原稿の ξ_{k+1}。公平な符号反転による期待値0。異なる日時・座標の交差モーメント0、同じ日時・座標で1。 |
| 351、1679 | `observe_flip_next`, `prefix_mean_zero_of_flip_odd`, `next_increment_conditional_mean`, `next_increment_conditional_covariance` | すべての到達prefixで次の増分の条件付き平均0、全座標の二次モーメント行列I。平均0も独立に証明するので共分散式でもある。 |
| 353 | `increment_norm_sq`, `increment_norm`, `next_increment_conditional_norm_sq`, `increment_second_moment` | 実際の `EuclideanSpace ℝ D` のノルムについて各経路で ‖ξ‖²=card D、‖ξ‖=√(card D)。条件付き・無条件の二次モーメントも同じ。 |
| 347–353 | `terminalWalk`, `sum_increment_coordinate_second_moment`, `terminalWalk_second_moment` | W_N=(1/√N)Σξ を定義し、N>0なら E‖W_N‖²=card D。独立性という未証明入力に頼らず、全交差モーメントと有限二重和から導出。 |
| 1673、1679 | `scaledIncrement`, `scaled_next_increment_mean`, `scaled_next_increment_covariance`, `scaled_next_increment_conditional_norm_sq` | ν√h ξ の条件付き平均0、共分散 ν²h I、ノルム二次モーメント ν²h card D（h≥0）。 |
| 351、1681 | `history`, `truncateHistory`, `history_reachable`, `history_mass_positive`, `prefixExpectation`, `prefix_tower`, `prefix_terminal` | 0≤k≤l≤Nの全prefixを定義。すべてのprefix質量が正で、各経路で E_k(E_l z)=E_k z、および E_N z=z。 |
| 1681、1695 | `conditional_contraction`, `prefix_contraction` | 任意のスカラー終端変数 z に対して全経路で |z|≤M なら各prefixで |E_k z|≤M。有限木のL∞収縮性。 |
| 1670、1679、1681 | `prefix_testing_identity`, `prefix_residual_orthogonal`, `adapted_increment_orthogonal`, `adapted_scaled_increment_orthogonal` | 任意の全履歴関数 u に対して E[(z−E_k z)u]=0、および E[ξ_{k+1,d}u]=0、ν√h版。Markov状態への依存限定なし。 |
| 351、型条件付き式 | `prefixExpectation_eq_prefixConditionalMean` | 全prefix過程の値と、`NoisePrior` で定義済みの正prefix事象の条件付き商が一致。 |

## 定義と証明方法

`NoisePrior.pathPrior N` は `Fin N → D → Bool` 上の一様確率分布であり、公平な全ビット積分布との一致は既に `pathPrior_fair_bit_factorization` で証明済み。この同一の分布を本モジュール全体で使う。

条件付き期待値は有限観測写像 `obs` に対する

`conditionalValue p obs z t = (Σ_{obs ω=t} p(ω) z(ω)) / (Σ_{obs ω=t} p(ω))`

である。一般有限分割では正質量を引数とするが、具体的なノイズprefixでは `history_reachable` と公平分布の正質量からその条件を実証する。tower の一般定理は粗い観測が細かい観測の関数であることを使い、具体的prefixでは切り詰め写像によるこの関係も証明する。towerも直交性も全prefix・全経路で成立する。終端日時Nを含む。

モーメント証明は1ビットだけを反転する有限集合の自己同型で和を並べ替える。反転されるビットの直前までのprefixは不変であり、奇関数の分子が自身の負に等しいことから0を得る。期待値を積の外へ出す操作は行っていない。

## 検証範囲と未完事項の区別

- **数学的誤り:** この局所対象範囲で見つかっていない。
- **明示されていなかった証明の補充:** 原稿で標準的事実として使用するprefix条件付きモーメント、tower、L∞収縮性を有限和で閉じた。
- **別表現による証明:** Mathlibの測度論的 `condExp` を使わず、有限正観測クラス上の条件付き商とすべての観測可測テスト関数との積分恒等式を証明した。これをMathlibのσ代数・測度の `condExp` と同一視する橋渡し定理は未実装。ただし本モジュールの主張は初めからこの実際の有限商について述べるため、その未実装橋渡しを仮定に隠していない。
- **未実装の解析:** PDE解の存在・大域正則性、二次Taylor展開の一様剰余、Gaussian極限、適合的noise comparison lemma全体は本モジュールでは証明していない。これらを本成果の帰結として扱ってはならない。
- **実装上の制約:** スカラーの条件付き期待値と座標ごとのモーメントが中心。Euclideanノルムの二次モーメントは実際のEuclideanSpaceで証明済み。一般Banach値の条件付き期待値は導入していない。

## 再現と監査

```
.tools/lean-4.24.0-darwin_aarch64/bin/lake build KM.NoiseMoments
.tools/lean-4.24.0-darwin_aarch64/bin/lake env lean scripts/noise_moments_audit.lean
```

ログ: `logs/noise_moments_build.log`、`logs/noise_moments_axioms.log`。
監査スクリプトは本モジュールの全theoremに `#print axioms` を適用する。
全定理で追加数学公理・sorryAxはなく、標準基礎公理 `propext`, `Classical.choice`, `Quot.sound` の部分集合のみを使用する。
