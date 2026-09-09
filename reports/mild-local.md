# 熱平滑化から局所 mild 解までの追加検証

対象は唯一原稿 `260908main5.tex` の `app:parabolic`、とくに 1568–1588 行の `eq:parabolic_mild`、`eq:heat_first_estimates` と Step 1 である。原稿は変更していない。

## 検証した数学

`KM/HeatSmoothingEvolution.lean` は、実 Gaussian 畳み込みによる正時間の平滑化作用素を、時間と有界一様連続な入力関数について共同連続にした。時間は任意の正時間で、空間は全 ℝ^d。d=0 も除外していない。

`KM/MildOperator.lean` では、連続な forcing F(s) が各時点で有界一様連続であるとき、

D_F(t) = ∫₀ᵗ P_r F(t−r) dr

を実際の C¹ 空間の Bochner 積分として構成した。r=0 の C¹ 値は 0 と定義しているが、この一点は Lebesgue 零集合である。正の r で証明済みの熱平滑化を適用し、ノルムを (1+√d/(ν√r)) sup_s‖F(s)‖ で支配する。逆平方根の積分可能性を実証しているので、非積分可能関数の積分を 0 とする Lean の規約には依存しない。

時間連続性は、固定した区間 [0,T] への indicator を用いて証明した。各固定 t に対し不連続になり得る lag r=t は零測度であり、その他では正時間の共同連続性が使える。共通の可積分な逆平方根上界による dominated convergence を適用し、t=0 を含む C¹ 値の時間連続性を得た。

`duhamel_value` は C¹ の値成分を取り出す連続線形写像が積分と可換であることと r=t−s の変数変換により、値成分が厳密に

∫₀ᵗ P_(t−s) F(s) ds

となると証明している。C¹ 型の微分成分は実 Fréchet 微分であり、独立に選んだベクトル場ではない。`nonlinearDuhamelPath` は実 N(u)=Du[f(u)] に適用した連続 C¹ path を構成する。forcing の endpoint projection は積分内の s∈[0,t]⊆[0,T] で恒等であり、`extendedForcing_at_mem` に明示されている。

`KM/MildFixedPoint.lean` は、B=‖f‖∞、L を実 f の大域 Lipschitz 定数、R≥0 を初期データの最大 C¹ ノルム上界として、

T = [4(√d/ν+1)(B+L(2R+1)+1)]^(−2)

を選ぶ。この時間は個々の初期データに依存せず、R,B,L,ν,d だけに依存する。0<T≤1 と

(T+2√d√T/ν)(B+L(2R+1)) ≤ 1/2

を証明した。したがって、任意の ‖u₀‖≤R について、実 mild map は半径 2R+1 の閉球を自身に写し、その球上で縮小する。これらの自己写像条件や縮小性を外から仮定していない。実 Duhamel 評価から導き、完備な閉球に Banach 固定点定理を適用した。

最終定理 `exists_local_mildSolution` は、同じ T に対し、実際の `IsMildSolution` を満たす連続 C¹ path、u(0)=u₀、最大ノルム ≤2R+1、原稿の和ノルム ≤2(2R+1)、同じ初期データを持つ任意の連続 C¹ mild 解との一致を返す。一意性の比較対象には新たなノルム半径仮定を課していない。差分評価 B‖Du−Dw‖+L‖Dw‖‖u−w‖ は一方の基準解のノルム上界だけを使うため、構成済みの解をその基準解にできる。

## 原稿との対応と補充

| 原稿 | Lean 宣言 | 判定 |
|---|---|---|
| 1570–1573, `eq:parabolic_mild` | `IsMildSolution`, `duhamel_value`, `isMildSolution_iff_fixedPoint` | 実熱作用素・実非線形項の mild 等式 |
| 1574, C¹ Banach 空間 | `BoundedC1`, `C1Path`（既存）、`nonlinearDuhamelPath` | 実微分・両成分の一様連続性、時間連続性 |
| 1575–1580, `eq:heat_first_estimates` | `positiveTimeHeatC1_*`, `duhamelKernel_norm_le` | 既存の actual Gaussian 平滑化を使用 |
| 1582–1587, 積分作用素の差分 | `duhamel_dist_le`, `nonlinearDuhamelPath_dist_le` | 原稿の係数、C_d=√d |
| 1588, 球の自己写像・縮小 | `mildMap_maps_ball`, `mildMap_contraction_on_ball` | 仮定へ移さず証明 |
| 1588, 局所存在時間の依存 | `localExistenceTime`, `localExistenceTime_bounds`, `exists_local_mildSolution` | 全初期データ ‖u₀‖≤R に共通の正時間 |

原稿で簡潔に扱われた C¹ 値の特異積分可能性、時間連続性、値成分との同一視を補助証明として展開した。数学的な誤りを修正した箇所ではない。

原稿の C¹ ノルムは ‖u‖∞+‖Du‖∞。実装の NormedSpace は max(‖u‖∞,‖Du‖∞) を使う。両者は max≤sum≤2max で同値であり、同じ連続関数空間を与える。最終解について和ノルムの有界性を係数 2 とともに返している。存在する解の集合を変更していない。

## 実行記録と限界

実行コマンドはプロジェクト内の固定 Lean 4.24.0 を用いた `lake build KM.HeatSmoothingEvolution`、`lake build KM.MildOperator`、`lake build KM.MildFixedPoint`。後二者の最終統合は `logs/mild-fixed-point-final.log` に残す。`exists_local_mildSolution`、`exists_local_mild_fixedPoint`、`isMildSolution_iff_fixedPoint`、Duhamel の連続性・値成分・差分評価の公理出力は `propext, Classical.choice, Quot.sound` のみ。

この成果は局所 mild 解の存在・一意性までである。全時間 [0,1] への延長、古典解への昇格、高階微分と空間・時間 Hölder 評価、有限ノイズ比較、ゲーム主定理全体の完証を意味しない。全時間延長のために、この実 mild 解から原稿の勾配 Volterra 不等式を導き、別途検証済みの Volterra 評価へ結ぶ工程が残っている。

## 続報: 実勾配の Volterra 不等式と restart 恒等式

`KM/MildGradientBounds.lean` の最終 build (`logs/mild-gradient-bounds-build.log`, 7381 jobs, exit 0) により、上記の「実 mild 解から Volterra 不等式への接続」は完了した。`mildSolution_gradient_volterra` は、実導関数の sup ノルム L(s) に対して原稿 `eq:gradient_volterra` を導く。`mildSolution_value_bound` は値成分について ‖u(t)‖∞≤‖u₀‖∞+B∫₀ᵗL(s)ds を導く。`pathGradientNorm_continuous` はこの L の時間連続性を実 C¹ path から証明する。

`mildSolution_c1Norm_lt_dataRadius` はこれらを既存の `value_gradient_lt_fixed_radius_on` に入力し、任意の 0≤T≤1 と実 mild 解について、原稿の和ノルムが初期データだけで決まる `mildDataRadius` 未満であると証明する。依存する公理は標準 3 つのみである。scalar Volterra inequality を構造体の仮定に移した結果ではない。

`KM/HeatLinear.lean` と `KM/HeatRestart.lean` は実 C¹ 熱作用素の線形性と積分交換、D_F(t+h)=P_hD_F(t)+D_(F(t+·))(h) を証明した（`logs/heat-restart-build.log`, 7382 jobs, exit 0、標準 3 公理）。過去区間の対角端点は零測度として扱い、先の任意 endpoint 値が restart 恒等式に影響しないことを含む。

この続報時点で、全時間解のための連続 path の貼合せと有限回 restart の統合を継続中である。全 [0,1] の存在と高階正則性はまだ完了と報告しない。

## 続報: 全時間 [0,1] の存在と一意性が完了

`KM/MildGluing.lean` は、二つの連続 C¹ path の共通端点が一致するとき、その貼合せが連続 C¹ path となり、両方が実 mild 解なら貼合せも実 mild 解であると証明した。restart 恒等式を実積分に適用している。時間区間の restriction も mild 性を保つ。

`KM/GlobalMild.lean` は、初期データ由来の固定半径 `mildDataRadius` から一定の正の `mildRestartTime` を選び、実解の既存端点でのノルムをその半径で評価する。N=floor(1/δ) まで有限帰納で延長し、その後もう一度延長して時間 1 を越え、最後に [0,1] へ restriction する。最大存在時刻や無限列の極限解を仮定していない。

`exists_global_mildSolution` は全 [0,1] の実 mild 解、初期条件、および全時間での原稿の和ノルム上界を返す。検証は `logs/global-mild-build.log`、7385 jobs、exit 0。

`KM/MildUniqueness.lean` は、二つの実 mild 解の距離について、実 forcing 差分と実 Duhamel 差分から Volterra 不等式を導く。0≤t≤1 では通常の積分も逆平方根核の積分に支配される（対角端点は零測度）。初期距離 L₀=0 の Volterra 評価から距離が全時間で 0 となる。`mildSolution_unique_on` は任意の既存区間 T≤1 での一意性を証明し、`exists_unique_global_mildSolution` は全 [0,1] における `∃!` を返す。比較対象の mild 解に人工的な半径仮定を追加していない。検証は `logs/mild-uniqueness-build.log`、7386 jobs、exit 0。

この全時間存在・一意性の最終定理とその推移的依存の公理は `propext, Classical.choice, Quot.sound` のみである。仮定は actual C¹ 初期データ、bounded continuous f とその大域 Lipschitz 条件、ν>0。PDE の存在、解析補題、自己写像性、縮小性、Volterra 不等式は定理の入力に残っていない。

原稿 Step 2 の全時間延長はこの段階で完了した。ただし成果は依然として mild 解の存在・一意性であり、古典解、Hessian と時間微分の Hölder 正則性、有限ノイズ比較、ゲーム主結果全体の完証は含まない。
