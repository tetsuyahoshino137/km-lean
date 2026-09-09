# 回路近似と有限状態構成の橋渡し

## 実行済みの関数近似

原稿 `lem:actuator` Step 3、1383–1397行の連続関数の近似を
`KM/CircuitApproximation.lean` に実装した。`Expr` は実定数、入力座標、加算、定数倍、
`clip(x,0,1)` だけからなる有限構文であり、任意連続関数や未証明の近似器を構成子に含まない。
有限個の clipped affine 演算を含む式は全入力空間で Lipschitz であることも帰納的に証明した。

`exists_expression_uniform` は任意のコンパクトな戦略領域上の連続実関数に対する一様近似を証明。
原稿の Bernstein 多項式→積→平方の近似に代わり、Mathlib の束版 Stone–Weierstrass を用いた。
証明の中で、任意の二つの実現可能な関数の min/max が、領域上の有限上界を使った
rescaled clip によって再び実現可能になることを実証している。
これは同じ結果を得る別証明であり、Bernstein の確率評価そのものを検証したものではない。

`exists_robust_expression` は値域が[0,1]の目標に対し、まず式eとそのLipschitz定数Lを選び、
その後にQを選ぶ。全x∈Σと、‖y−x‖∞≤1/Qを満たす任意の入力yに対し、
|eval(e,y)−F(x)|<εを保証する。yはΣの外でもよいため、probeの読み取りで単体条件が
厳密に保存されない場合も包含する。最後のclipは誤差を増やさず、出力は[0,1]に入る。

`GateEvaluation` は各clip節点で原稿のcontroller/output両方の二値最適反応条件を要求する
局所回路の評価関係である。`every_gate_evaluation_eq` により、任意のそのような評価が
厳密な式の値と一致する。無差別時の混合を選別していない。
ただし、実際のelaborationの全BNEがこの関係を満たすことは、状態配置から別途導く必要がある。
中間値の符号化、helperのactive/passive状態、質量・正常性の全構成はこのモジュールの外にある。

`logs/circuit-approximation-build-3.log` と独立意味監査
`logs/circuit-semantic-audit-build.log` は成功。再帰的公理依存は標準3つのみ。

## 実際の有限elaborationを作る基盤

`KM/FiniteStateBuilder.lean` は、有限atom集合Ω、固定確率p、各atomで観測される
全タイプ組、利得表から、元の `Elaboration I A` を構成する。
プレーヤー集合Iと各Aiは変わらない。全タイプについて正質量のatomで到達可能であることを入力に、
共通priorを有限pushforwardとして作り、正周辺・有限性・当該構成内の利得有界性を証明する。
有界性は当該有限利得表から得ており、構成の族全体の共通上界は要求しない。

観測される全タイプ組がatomを区別する場合、指定したatom利得と実際のEの利得が一致する。
`build_normal_iff` は正確なnormalityを、すべての正確率atomとすべての行動プロファイルでの
gとの一致へ戻す。追加atomも検査対象である。
`build_outcome` と `build_interimNumerator` は、全行動分布とタイプ別の非正規化利得を
実際のatom有限和と同一視する。後者の積は相手だけを含む。
`build_bne_exists` は既に証明した有限BNE存在をこの構成へ適用する。

この基盤に渡す全helperタイプ・atomの列挙、観測の単射性、各利得式の実現と全質量の予算は
まだ主actuator構成として結線していない。基盤の入力条件を、実装命題の証明済みの代用品にしない。
