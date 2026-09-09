# ガウス熱作用素の生成作用素と mild 方程式の時間微分

対象は唯一の基準原稿 `260908main5.tex`、付録 `app:parabolic` の Step 0（1569–1584 行）、Step 5–6（1641–1662 行）。原稿は変更していない。本報告は解析のこの工程のみを扱い、論文の主定理全体の完証を意味しない。

## 検証された数学

- `KM.GaussianCovariance` は実際の `gaussianLaw d ν t` に対し平均 0、共分散 `ν²t δᵢⱼ`、任意の連続双線形写像 B について `E[B(Z,Z)]=ν²t trace(B)` を証明した。各積分の可積分性も実証した。分布は既存の積ガウス測度を EuclideanSpace に移したものと同一である。標準ガウスの `ν√t` 倍による分布の同定は退化した `t=0`、`ν=0` も含む。
- `KM.TaylorSecondUniform` は実際の二階 Fréchet 微分の一様連続性から、任意 ε>0 に対して、すべての基点 x に共通の δ>0 を選び、二次 Taylor 剰余を ε‖h‖² 以下に抑えた。また Hessian の全空間上界 M から全 h で 2M‖h‖² の上界を得た。
- `KM.HeatGenerator.heat_generator_tendsto` は実際の熱畳み込みについて `(P_t φ(x)−φ(x))/t → (ν²/2)Δφ(x)` を証明した。`heat_generator_hasDerivWithinAt` はこれを実時間の `t=0` における右微分として宣言する。Δ は Mathlib の Euclidean Laplacian であり、独自に置いた演算子ではない。
- `KM.HeatGeneratorUniform.heat_generator_uniform` は同じ生成作用素の極限を全空間について一様に強化した。任意 ε>0 に対し、十分小さいすべての正時間 t で、すべての x の商の誤差が ε 未満になる。空間点に依存しないスカラー優関数を標準ガウス上で積分し、原稿 Step 6 の一様収束の量化を保持した。
- `KM.HeatBCFTime` は任意 Banach 空間に値を持つ bounded uniformly continuous 関数について、熱作用素の全時刻における強連続性と、時間・入力の共同連続性を証明した。
- `KM.MovingIntegral.movingIntegral_hasDerivAt_zero` は共同連続な G に対し `d/dt|₀ ∫₀ᵗG(t,s)ds=G(0,0)` を実証した。`KM.DuhamelTime` はこれを実際の `∫₀ᵗP_(t−s)q(s)ds` に適用した。値は BCF 空間で微分されるため、空間点について一様な微分である。既存の C¹ 値 Bochner 積分の値成分にも接続した。
- `KM.MildTimeDerivative.mildSolution_restart_c1` は actual mild solution 自体に対して `u(t+h)=P_hu(t)+∫₀ʰP_(h−s)N(u(t+s))ds` を C¹ 空間の等式として証明した。先行する Duhamel 分割の証明で積分対角点を零測度として扱っている。

## 条件付き接続の範囲

`mildSolution_hasDerivWithinAt_right` は、構成した actual mild solution と、固定 t<T における実際の空間 C² 性、実際の Hessian の全空間有界性・一様連続性から、右時間微分

`∂⁺_t u(t,x) = (ν²/2) Δu(t,x) + Du(t,x)[f(u(t,x))]`

を証明する。`mildSolution_classical_at_of_spatial_regularity` はさらに各 x における実際の Hessian の時間連続性を明示的に仮定し、0<t<T で両側の `HasDerivAt` を結論する。右微分から両側微分への移行は `KM.RightDerivativeRegularity` の実証した FTC による。これらは空間正則性を仮定に隠して完証と呼ぶものではない。入力として残っている空間 C²、Hessian UC・bound、時間連続性を、別工程で証明中の実際の Duhamel 正則性により充足する必要がある。

時間依存の評価を微分したゲームの最適化問題への変更は行っていない。この段階の微分は PDE の独立変数 t,x に関する通常の解析である。非線形項は原稿通り `Du f(u)` で、f の微分は仮定・使用していない。

## 補った議論と原稿との対応

Step 6 の熱生成作用素を、Taylor 展開と固定標準ガウス上の優収束定理で詳しく補った。同じ結論に至る補助証明であり、原稿の数学的修正ではない。優関数には実証済みの二次モーメントだけを用い、2+β 次モーメントの未証明入力は置いていない。縮む時間積分は単位区間への変数変換と共同連続性で微分した。右微分から古典微分に移る際に右辺の時間連続性が必要であることを宣言の仮定に明示した。

全区間 mild 解の存在・一意性は先行する `GlobalMild`、`MildUniqueness` で検証済みだが、本工程だけでは `lem:parabolic` の全 Hölder 評価や端点の古典性まで完了したとはしない。有限ゲームの BNE の一意性とも別の主張である。

## 実行記録

固定環境はプロジェクトの Lean 4.24.0 / 固定 Mathlib revision。以下の `lake build` は実際に終了コード 0 を確認した。

| module | 最終確認ログ | 結果 |
|---|---|---|
| GaussianCovariance | `logs/gaussian-covariance-build.log` | 7358 jobs 成功 |
| TaylorSecondUniform | `logs/taylor-second-uniform-build.log` | 7352 jobs 成功 |
| HeatGenerator | `logs/heat-generator-build.log` | 7362 jobs 成功 |
| HeatGeneratorUniform | `logs/heat-generator-uniform-build.log` | 7363 jobs 成功 |
| HeatBCFTime, MovingIntegral | 後続 `logs/duhamel-time-build.log` および `logs/mild-time-right-build.log` | 依存として成功 |
| DuhamelTime | `logs/duhamel-time-build.log` | 7380 jobs 成功 |
| MildTimeDerivative, RightDerivativeRegularity | `logs/mild-time-right-build.log` | 7394 jobs 成功 |
| MildClassical | `logs/mild-classical-build.log` | 7395 jobs 成功 |

各ファイル末尾で主要宣言の `#print axioms` を実行し、すべて `propext, Classical.choice, Quot.sound` のみだった。独自公理・`sorryAx` への依存はない。ただし公理依存が標準のみであることは、上記の条件付き定理の数学的入力まで証明済みであることを意味しない。過去の失敗ログも残しており、成功判定には表の確認済みログを用いる。

## 後続の完証による更新

その後 `MildTimeVectorRegularity` と `ParabolicClassicalExistence` をビルドし、上記の条件付き空間入力を実際の smooth compact 初期値からすべて充足した。端点を含む古典方程式と全 Hölder 評価までの最終結果・適用範囲は `reports/parabolic-classical.md` に記録する。条件付き補助定理は依存を追跡できるよう残している。
