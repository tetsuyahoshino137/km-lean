# 例外集合と Direct Belief Correction の検証記録

対象原稿は `paper/260908main5.tex` のみ。元 TeX・PaperStyle・Reference は変更していない。旧版、過去報告、他モデルの判断を正しさの根拠としていない。

## 到達点

**一般の Direct Belief Correction（`lem:isotopy`、1206–1219 行）を、定理文の全条件を含めて Lean で証明した。**

- `KM/DirectBeliefCorrectionProof.lean:13` の `directBeliefCorrectionAt_generic` は、任意の矩形 `G : PayoffMatrix m (n + 1)` と `G ∉ exceptionalSet m (n + 1)` から `DirectBeliefCorrectionAt G` を結論する。
- 同ファイル146行の `directBeliefCorrectionStatement_proved` は、`KM/BeliefCorrection.lean` に定義した一般命題 `DirectBeliefCorrectionStatement` そのものを証明する。任意の正の m,k、正の r,C の存在、任意の許容 κ、任意の λ≥2Cκ、simplex 値写像 R の joint continuity、全ての tie を含む maximizer 集合の一致、e=0 での恒等性、support inclusion を含む。
- `KM/Genericity.lean` の `KM.exceptionalGames_null` は、pure payoff ties H を含む原稿どおりの full-payoff exceptional set Z の Lebesgue 零性を証明する。

実行環境は Lean 4.24.0 / Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。上記三定理の recursive axioms は **`[propext, Classical.choice, Quot.sound]` のみ**。`sorryAx`、追加 axiom、未証明の幾何条件はない。最終構成は実際の有限 chain index、閉領域、Gram 座標、補正式、領域選択と有限貼り合わせを定義している。難しい主張を structure/typeclass の未証明 field に置き換えていない。

この報告は例外集合と Direct Belief Correction 担当部分の完了を示す。原稿の主定理・系全体の Lean 証明が完了したという報告ではない。

## 例外集合の忠実な定義と零性

`KM/ExceptionalSet.lean` は `eq:row_list`（981–993 行）と `eq:exceptional_set`（995–1007 行）をそのまま実装する。

- 支払表は `Fin m → Fin k → ℝ`。正方行列を仮定しない。
- row labels は coordinate rows、a<b を満たす比較 rows、all-ones row の直和。値が偶然等しい異なるラベルを同一視しない。
- 小行列は `Fin k ↪ RowLabel m k` で相異なる k 個の row labels を選択する。
- 行列式は `MvPolynomial (Fin m × Fin k) ℝ` の実際の多項式。保持条件は多項式としての `≠ 0` であり、点での非零と混同しない。
- 全ての行順を許すので同じ零集合を重複列挙するが、行順による行列式の符号変化と保持条件の不変性も証明した。
- generic な表で消える row determinant は恒等零であり、別の全ての表でも消える。重複ラベルを持つリストも、実際の重複行列式零性で扱う。

`KM/PolynomialNull.lean` は `lem:null_zero_set`（1013–1020 行）の証明を実装する。非零一変数多項式の有限根集合、非零係数の選択、`finSuccEquiv` による変数分解、帰納法、Fubini から、任意有限変数の非零実多項式の零集合が Lebesgue 零集合であることを証明した。矩形支払座標への curry/uncurry と Haar 測度の絶対連続性も実行した。

`KM/Genericity.lean` は local 変数を full game payoff の相異なる座標へ埋め込み、多項式 rename の非零性を保つ。比較行列式と pure unilateral payoff ties の各 cylinder を零集合として、全プレイヤーに有限和を取る。これにより H を含む `KM.exceptionalGames_null` が得られる。

## Direct Belief Correction の証明経路

### 候補頂点と局所符号不変性（1233–1245 行）

`AffineCandidates`、`GeometryStability`、`CandidatePersistence` は以下を実際の行列・候補から証明する。

1. row の摂動は `rowDelta e r` 倍の all-ones row。正規化行を固定した行加算により、候補行列式は全 e で不変。
2. 固定逆行列から affine candidate を定義し、座標和1、active equations、affine 性、連続性を証明。
3. 正規化行を別の row で置き換えた determinant の零性と、その row の candidate 評価が零であることの同値を、kernel vector と可逆性から証明。
4. genericity により baseline で零の row 評価は全 e で零。有限個の非零連続評価について共通正半径を取る。
5. 全候補の符号、support、feasibility、一致関係が同じ近傍で固定される。

正規化行を最初に置く規約を使う。原稿の最後に置く規約との差は証明済みの行順変更だけで、候補方程式は同じ。k=n+1 とし、k=1 の空 row list も扱う。

### 頂点・セル・面（1247–1253 行）

`SignCells`、`ActiveConstraints`、`RowBasis`、`CellVertices`、`CellStability`、`CellFaces`、`StrictCells`、`CellClosurePattern` により次を証明した。

- weak/strict sign cells は実際の有限等式・不等式集合として定義され、weak cells は閉・compact・convex。
- feasible nonsingular candidate と weak cell の actual extreme point は同値。逆向きでは active rows と正規化行の共通 kernel が零であることを幾何から証明し、独立 row subsystem を実際に選ぶ。
- extreme points は有限で、その convex hull が weak cell 全体に等しい。
- vertex–cell incidence、weak/strict cell の非空性、全セルの包含関係が共通近傍で固定される。
- 各 strict 条件の vertex witness を中点で繰り返し混ぜ、同時に全 strict 条件を満たす点を得る。非空 strict cell の closure は weak cell。
- 二つの weak cells の交差は各セルの convex な `IsExtreme` subset、すなわち共通の面。
- 非空 weak cell 上で恒等零となる row の sign を zero に変えた明示的 pattern により、その weak cell を非空 strict cell の closure と同定する。したがって非空交差が cell closure であることも証明済み。

### 重心と必要な上界（1255–1275 行）

`CandidateBounds` と `CellBarycenters` は各 baseline cell の**異なる実際の extreme points**を index として用いる。各点に candidate を選び、共通近傍内の actual vertices への単射・全射を証明したので、`cellBarycenter` は原稿どおり全頂点の平均である。

固定逆行列の係数から絶対座標上界を導き、baseline feasible candidate の正の各座標について slope/coordinate の有限和を取って `commonRelativeSlope ≥ 1` を明示構成した。genericity による零座標の持続と合わせて、全重心の相対上界を証明する。平均の連続性、座標和1、同じ厳密符号セルへの所属、prescribed correction の確率性、mixback は全て実行済み。

### 顔鎖の独立性・被覆・overlap（1029–1033 行、1255 行）

`ChainIndependence` は proper nested cells の支持 row を抽出し、前の面の span を消し次の strict point を消さないことから、顔鎖上の重心の線形独立性、したがって affine independence を証明する。

`RayBoundary` と `BoundaryFaces` は、strict point b から q を通る ray の最大 feasible parameter を、閉かつ上に有界な実数集合の supremum として構成する。到達点が strict に残れば active-direction 補題でさらに進めるので、必ず proper boundary face に到達する。proper face の finite extreme-point 数は減少する。

`FaceChainCoverage` はこの実際の頂点数への強帰納法で、任意の simplex 点を顔鎖上の重心の凸結合へ分解する。`all_face_chains_cover_simplex_radius` は genericity から同じ baseline chain 群が全 e で simplex 全体を覆うことと、鎖長≤k を証明する。

`ChainWeights` と `ChainOverlap` は二本の鎖の overlap を直接扱う。最後の正の重みを持つ face は補間点の row signs から一意に定まり、その face の支持 row で最後の重みを相互比較して一致させる。zero 末尾を除去し、残りに二重帰納することで、同じ幾何点を表す二本の鎖について任意の face-label 値への補間が一致する `face_chain_interpolation_unique` を得る。simplicial-complex の intersection property を仮定していない。

### Joint continuity と全補正写像（1277–1295 行）

`RectangularCoordinates` は列独立な任意の矩形 A に対し、AᵀA の determinant が非零であることを kernel と dotProduct から直接証明する。Gram 逆行列座標の left-inverse と joint continuity を示すため、短い鎖を最大鎖へ延長する定理は不要である。

`FiniteChainCorrection` は長さ≤k の全 baseline good chains を有限 index として定義する。各領域は「Gram 座標が非負」かつ「A による再構成が q に等しい」という実際の閉集合である。`DirectBeliefCorrectionProof` はこれらの領域が全 domain を覆い、局所補正式が overlap で一致することを既証明の定理から導く。`FinitePasting` の証明済み有限閉貼り合わせを適用し、**実際の** raw map を構成して simplex 値へ持ち上げる。

`WeightedSigns` と `InterpolatedCorrection` は任意の短い鎖について非負補間の row signs と support を制御し、全 tie を含む maximizers equality を導く。e=0 では頂点補正が同じ重心となるので、再構成式から R(q,0)=q を得る。

最終定理は C=2·commonRelativeSlope、r=構成済み幾何近傍半径を取る。元の κ,λ 条件から λ>0 と必要な相対上界を導き、`DirectBeliefCorrectionStatement` の全量化を満たす。

## 原稿との相違の分類と残事項

| 箇所 | 分類 | 実行した証明と影響 |
|---|---|---|
| `lem:null_zero_set`、1013–1020 行 | 同じ帰納法の測度論部分の一般化 | 有界 box ごとの Fubini の代わりに Mathlib の σ-finite product 版を直接使う。零性は無条件に証明済み。 |
| `lem:polytope_hull`、1022–1027 行 | 必要な特殊形の別証明 | weak sign cells について、頂点有限性と Krein–Milman、有限 convex hull の閉性から hull 等式を得る。一般の全有界 polyhedron を定式化したわけではないが、下流に必要な命題は完全に閉じた。 |
| 1253 行の非空交差が cell closure という記述 | 通常の省略を補完 | 恒等零 row の sign を明示的に変更して同定した。空交差は empty face として扱い、反例や実質的誤りではない。 |
| `lem:barycentric`、1029–1033 行、1255 行 | 必要な特殊形の別証明 | 独立性、ray と頂点数帰納による被覆、長さ帰納による overlap を直接証明。一般 polytopal complex 理論全体を構築せず、必要な有限 sign arrangement を完全に扱った。 |
| 1257–1269 行の max/min 定数 | 同じ存在命題への別の明示上界 | 逆行列係数の上界と正座標比の有限和を使う。定数の値は異なり得るが、必要な相対上界と正性を証明し、定理文の条件は弱めていない。 |
| 1284–1286 行の maximal simplex の正方逆行列 | より短い鎖も扱う別証明 | 全鎖の矩形 Gram 逆行列、再構成等式を含む閉領域を使い、最大鎖への延長を不要にした。joint continuity を実際に証明した。 |
| Direct Belief Correction 全体 | 完全に実行証明済み | 担当 lemma の未解決依存はない。主定理・系への接続は全体統合作業の担当範囲。 |

本担当範囲では原稿の数学的反例・実質的誤りは確認されなかった。初期段階で未形式化だった頂点、被覆、overlap、上界、貼り合わせは、上記の証明により全て解消した。ライブラリに直接の barycentric subdivision 定理が見つからなかった点も、未証明仮定による代用ではなく、必要な特殊形の実際の証明で解決した。
