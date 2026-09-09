# 独立した定義・宣言の意味監査

2026-09-09。モデル・系担当エージェントが、**他の担当者が作成した** `KM/Targets.lean`, `KM/ExceptionalSet.lean`, `KM/PolynomialNull.lean`, `KM/Genericity.lean`, `KM/Gate.lean`, `KM/Regularization.lean`, `KM/RegularizedResponse.lean` を読み、通常の数学へ戻して最新版原稿と照合した。自分で実装した `Model.lean`, `Corollary.lean`, `OnePlayer.lean` の自己点検とは区別する。

## 主定理の量化と定義

`MainTheoremStatement` を展開すると、次の命題になる。

有限Iと有限集合Aiを固定し、全iについて|Ai|≥2なら、全利得表gでg∉Zを満たすものすべてについて、任意のε>0とρ>0に対して、一つのelaboration Eが存在し、

1. Eの各タイプ集合は有限である。
2. 全員正常な事象の事前確率は1−ε以上である。
3. Eには少なくとも一つBNEが存在する。
4. Eの全BNE対(σ,σ′)から得られる **全状態の行動分布** のTV距離を集めた実数集合の上限はρ未満である。

Eの存在量化は均衡対の量化の外側にある。均衡を選んでからEを選ぶ定式化ではない。`outcomeDiameter` は `sSup outcomeDistances` であり、各距離が個別にρ未満であるという述語への置換も行っていない。BNE非空性を明記した点は原稿104行の補足を反映し、空集合の上限に依存する証明を排除する。

69行の全プレーヤーの行動数条件は `PaperActionHypothesis` に保持される。一般の定義や条件付きの系の論理補題には不要なので、そこでより広い有限集合に定義されていることは主定理の範囲を変えない。後段の一行動プレーヤーの追加的議論を本文の主定理に混在させていない。

`MainTheoremStatement` という名前の宣言は命題を**定義したもの**である。現時点でこの一般命題の証明が提供された、という意味ではない。`corollaryStatement_of_mainTheoremStatement` はこの一般命題を明示の引数 `hmain` として受け取る条件付き定理である。

## 例外集合の忠実性

`gameMatrix g i` はAiとA−iの有限列挙から作るmi×ki行列であり、ki=|A−i|である。列は対戦相手全員の完全な行動プロファイルであって、相手の独立混合や一人の行動に縮小されていない。

`RowLabel m k` の三つの種類は、k個の座標行、a<bなる各行動対の利得差行、全成分1の行である。`RowSelection m k := Fin k ↪ RowLabel m k` はk個の**異なる行ラベル**を選ぶ。各選択について行列式多項式を作り、その形式多項式が0でない場合だけ零点集合を採用する。原稿981–1007行の恒等的に0の多項式の除外を正確に保持している。単に「評価値が0にならないゲーム」や「信念補正が存在するゲーム」をgenericと再定義していない。

Leanでは選択した行のすべての順序を許すため、原稿が一つの固定行順で表す同じ零点集合が重複する。行を置換すると行列式が符号倍になるので、零点集合と恒等的に0かどうかは不変である。従ってこの重複は和集合を変えない。この順序に関する説明は数学的照合であり、原稿の特定の未定義の列挙順序との同値を独立のLean定理にしてはいない。

`pureTieSet` はa≠bと全相手純粋プロファイルcについて `g_i(a,c)=g_i(b,c)` の和集合。`exceptionalGames` はその全プレーヤー和集合Hと、行列式による全Ziの和集合との和集合であり、原稿のZ=H∪⋃iZiと一致する。Hが他の成分に実は含まれるかどうかに関係なく、原稿通りHを明示的に残している。

## 全利得空間での零性

`globalPolynomial i p` は局所行列の変数を全利得空間の変数 `(i,a)∈I×A` へ単射的に付け替える。`gameVariable_injective` と `globalPolynomial_ne_zero` により、非零の局所形式多項式が全利得空間でも非零である。`globalPolynomial_eval` はその評価値が元の局所行列の評価値と一致することを証明する。他プレーヤーの利得座標は自由なままである。

`PolynomialNull` の証明は変数数による帰納法。非零多変数多項式を最後の変数についての一変数多項式として展開し、非零係数多項式を一つ選ぶ。その係数が消える下次元集合は帰納法で零集合。それ以外のファイバーでは非零一変数多項式の根は有限なので零集合。可測性を確認してFubiniを適用する。有限変数の列挙変更は体積保存、平坦な変数表と二重添字の利得表との移行は線形同型に沿うHaar測度の絶対連続性を使う。

`exceptionalGames_null` の宣言は `volume exceptionalGames = 0` であり、局所Ziだけの零性ではない。多項式零集合の零性を引数や構造体のフィールドへ移していない。古い中間補題 `exceptionalSet_null_of_polynomial_null` には明示の条件があるが、最終 `exceptionalSet_null` と `exceptionalGames_null` は証明済みの `PolynomialNull` を使って条件を閉じている。

## 正則化応答と局所ゲート

`response η Y` はコンパクトな有限単体上で連続関数 `x·Y−η‖x‖₂²` を最大化する点から構成する。η>0のとき最大化点は一意である。`support_iff_eq_response` は固定したYについて `supp x⊆argmax(Y−2ηx)` と `x=response η Y` の同値。Yの戦略依存を微分した最適化問題ではない。

`response_is_projection` は `response η Y` が `Y/(2η)` に最も近い単体上の点であるという全候補との距離比較を証明する。これはEuclidean projectionの数学的特徴づけである。Mathlib固有の射影演算子名との等式を別途記述したものではない。`response_euclidean_lipschitz` は二乗和の平方根を使い、厳密にEuclideanノルムで

\[
\|f(Y)-f(W)\|_2\le\frac{\|Y-W\|_2}{2\eta}
\]

を述べる。Leanの素の関数型に入るsupノルムと混同していない。`response_strong_bound` とCauchy–Schwarzによる同じ評価の別証明であり、元原稿405–423行の射影の非拡大性を引用する経路とは異なる。

`gate_output_eq_clip` は全二値最適反応対(y,z)についてz=clip(ℓ,0,1)を主張する。内点と両端点のケースを分け、無差別時の混合を排除していない。ただしこれは1351–1365行の局所インセンティブ計算であり、state/type/priorを構成する `lem:actuator` 全体の証明ではない。

## 監査の限界

この文書の意味照合はエージェントによる独立の数学的読解であり、TeX構文とLean構文の意味的同値を機械的に証明したものではない。一般人数の主定理、Direct Belief Correction全体、actuator全体、finite realization、PDEと有限ノイズ比較は、これらの定義・局所補題の検証だけでは閉じない。実際のbuild結果と公理依存は各ログおよび統合検証記録に従う。

監査時に `lake build KM.Genericity KM.RegularizedResponse` を独立に実行し、成功した（exit 0）。`exceptionalGames_null`, `support_iff_eq_response`, `response_euclidean_lipschitz` の公理依存はいずれも `[propext, Classical.choice, Quot.sound]` のみ。実行記録は `logs/semantic-audit-build.log`。

## 有限回路による一様近似の独立監査

他の担当者が作成した `KM/CircuitApproximation.lean` を改めて読み、原稿 `lem:actuator` Step 3（1383–1397行）と照合した。以下は同ファイルの宣言を通常の数式に戻したものであり、モデル担当の自己点検とは区別する。

`Expr P`（10–15行）は有限個の入力座標、実定数、加算、実数倍、区間[0,1]への切り詰めだけからなる有限式である。任意の連続関数を一つの演算として埋め込む構文や、未実装の乗算ゲートは含まれない。`Expr.eval` はこの構文の通常の評価であり、`Expr.exists_lipschitz` は有限次元入力の最大ノルムに関する大域的Lipschitz定数の存在を帰納的に証明する。

`exists_expression_uniform`（127–139行）は、有限次元実空間の任意のコンパクト部分集合S上の連続実関数fとε>0について、一つの有限式eが存在して

\[
\forall x\in S,\quad |e(x)-f(x)|<\varepsilon
\]

となることを述べる。証明は**原稿とは異なるが同じ近似結論を与える証明**である。有限式で表せる連続関数の集合は定数を含み、相異なる2点を任意の指定値で分離でき、最大・最小を取る演算に閉じる。最大は適切なR>0により

\[
\max(f,g)=g+R\,\operatorname{clip}((f-g)/R,0,1)
\]

と表せる。この部分束に対するStone–Weierstrassの定理をMathlibから用いて稠密性を得る。原稿のBernstein多項式の確率的評価、積を平方へ帰着する恒等式、一変数の区分線形近似の列は形式化していない。それらを仮定へ移したのでもなく、別経路で近似命題を証明している。Sを直接扱うため、周囲の立方体への射影による連続拡張もこの別証明には不要である。

`exists_robust_expression`（158–188行）は0≤f≤1も仮定し、次の**順序**で対象を選ぶ。

\[
\exists e\;\exists L\ge0:\quad
 e\text{ は }L\text{-Lipschitz},\quad
 e(\mathbb R^P)\subset[0,1],\quad
 \forall x\in S,\ |e(x)-f(x)|<\varepsilon/2,
\]

その後で自然数Q>0を選び、すべてのx∈Sとすべてのy∈ℝ^Pについて

\[
\|y-x\|_\infty\le1/Q\quad\Longrightarrow\quad |e(y)-f(x)|<\varepsilon
\]

を得る。近似式とそのLipschitz定数を固定してからQを選ぶ順序を保持している。入力誤差を持つyは単体Sに属する必要がない。原稿の誤差配分2γ/3とγ/3に対し、この証明ではε/2ずつを使うが、同じ要求精度に達する。最後のclipが目標範囲[0,1]の関数への誤差を増やさないことも別補題で証明されている。

`GateEvaluation x e a`（193–201行）は、入力xを固定し、有限式eの各clip節に対して実際の二値最適反応条件

\[
 y\in BR(a_{\rm in}-z),\qquad z\in BR(y-1/2)
\]

を課した局所的評価関係である。定数・入力・加算・実数倍の節は通常の算術評価を課す。`every_gate_evaluation_eq`（203–210行）は、この関係を満たす**すべての**節点評価について最終出力が厳密にe(x)に等しいと証明する。無差別なcontroller/outputの混合を選んで排除していない。入力xを元戦略そのものと同一視する命題ではなく、probeによる入力誤差は前段の頑健近似定理で別に処理する。

これらの宣言に未証明の近似定理や「すべてのBNEでこの値を計算する」というフィールドはない。一方で、`GateEvaluation` 自体は実際のelaboration Eの `IsBNE` から抽出したものではまだない。算術節は理想的なaffine readとして定義されている。各中間値を[0,1]に符号化してタイプに保持させる手続き、probe/read/output状態の事前分布と利得、正常タイプの全状態での利得一致、補助状態の質量と定数の一様評価は、実際のEの構成に接続する際の未完部分である。このため、Step 3の関数近似・局所ゲート評価を検証済みとし、`lem:actuator` 全体を検証済みとはしない。

監査時に `lake build KM.CircuitApproximation` を独立に実行し、成功した（exit 0）。`exists_expression_uniform`, `exists_robust_expression`, `every_gate_evaluation_eq` の再帰的公理依存はいずれも `[propext, Classical.choice, Quot.sound]` のみ。記録は `logs/circuit-semantic-audit-build.log`。
