# Direct Belief Correction の独立逆翻訳・意味監査

監査日: 2026-09-09。唯一の数学的基準は読み取り専用
`paper/260908main5.tex`、1206–1295 行。
対象は `BeliefCorrection.DirectBeliefCorrectionAt` / `DirectBeliefCorrectionStatement` と
`DirectBeliefCorrectionProof.directBeliefCorrectionAt_generic` /
`directBeliefCorrectionStatement_proved`。
定義・完成証明・具体的幾何近傍、Gram 座標、貼り合わせ、比較・支持の依存補題を読んだ。
監査対象の Lean ソースは変更していない。

**判定:** 宣言は原稿の補正写像に関する全結論と一致する。
共同連続性・coverage・overlap・simplex 値を未証明のフィールドとして受け取る形への
置換はない。原稿の零集合測度に関する結論は `DirectBeliefCorrectionStatement` 自体に
含まれないが、別の無条件定理 `exceptionalSet_null` で既に証明されている。
両定理を合わせれば、原稿 1206–1216 行の幾何補題の全主張が得られる。

## 宣言を通常の数式へ戻したもの

任意の正整数 `m,k` と実 `m×k` 行列 `G ∉ Z_{m,k}` に対して、
`r_G > 0`、`C_G > 0` が存在する。任意の

\[
0<\kappa<r_G,\quad C_G\kappa\le\tfrac12,\quad
\lambda\ge2C_G\kappa
\]

について、**この `κ,λ` を固定した後に**

\[
R:\Delta_k\times[-\kappa,\kappa]^m\longrightarrow\Delta_k
\]

という共同連続写像が存在し、全 `q,e` について

\[
\operatorname{argmax}_a
 \left(G\frac{q+\lambda R(q,e)}{1+\lambda}\right)_a
=\operatorname{argmax}_a((Gq)_a+e_a),\qquad
R(q,0)=q,\qquad \operatorname{supp}R(q,e)\subseteq\operatorname{supp}q.
\]

`simplex k` は各座標非負かつ総和 1 の subtype で、境界を含む。
`errorBall m κ` は全座標で `|e_a| ≤ κ` の subtype、すなわち有限次元の sup-norm 閉球。
`Continuous R` は両 subtype の積位相上での連続性であり、
各 `e` を固定した `q` だけの連続性に弱めていない。
`R` の `κ,λ` に関する連続依存は主張せず、原稿も要求しない。
`λ` の上限や `λ=2C_Gκ` への制限は追加されていない。

`maximizers v = {a | ∀ b, v_b ≤ v_a}` なので、等式は全 ties を含む集合等式。
単一の選択済み最大化子や一方向の包含への弱化はない。
support のコード上の形は `q_c=0 ⇒ R(q,e)_c=0`。
非負確率ベクトルでこれは原稿の支持包含と同値である。
定義域の誤差ゼロは必ず含まれ、正規化 `R(q,0)=q` は同じ写像の性質として証明される。

## generic な行列の意味と零集合

`ExceptionalSet` は座標行、`a<b` の各 payoff-difference 行、全 1 行の
**row labels** を取り、`k` 個の相異なる labels の行列式を使う。
採用条件は形式多項式 `determinantPolynomial s ≠ 0`、除外条件はその `G` での値が 0。
従って恒等的にゼロの行列式を除外しており、例えば三つの差分行の線形従属を
「genericity により非零」と誤って仮定してはいない。
コードは全ての行順序を列挙するが、`determinantPolynomial_reorder` により符号しか
変わらず、零集合の重複列挙にすぎない。

`exceptionalSet_null m k` は、この実際の finite union の Lebesgue 測度が 0 と証明する。
非零多項式の零集合測度を未証明入力とする中間定理は存在するが、最終の
`exceptionalSet_null` は `PolynomialNull` の実際の証明でその入力を解消する。
`DirectBeliefCorrectionStatement` の仮定はこの `Z_{m,k}` の外という条件であり、
補正写像の存在を genericity の定義へ埋め込んだものではない。
長方形行列をそのまま扱い、`k=1` も含む。

## 実装した証明と原稿の関係

| 原稿 | 確認した実装・証明範囲 |
|---|---|
| Step 1–3 | `generic_geometry_neighborhood hG` は具体的な candidate/cell/barycenter の定理を用い、共通半径、strict-cell membership、proper inclusion の維持、全 simplex の face-chain 被覆を実際に導く。完成定理の引数は `G,hG` のみ。 |
| Step 4 | `commonRelativeSlope G = 1 +` 有限個の相対傾きの和、`C_G=2θ` を使う。原稿の max/min 定数とは違う有効な上界であり、実際の逆行列座標と generic なゼロ持続から相対増加を証明している。simplex 出力の非負性を仮定していない。 |
| Step 5 | 全ての有限 face chain を使用し、短い chain にも `(AᵀA)⁻¹Aᵀq` の Gram 座標を定義する。列の線形独立性、Gram 行列式非零、座標の共同連続性を証明する。これは原稿の maximal square simplex の逆行列を使う方法の代替実装で、maximal chain への延長を追加仮定にしていない。 |
| Step 5 | 各閉領域は `A(e)W(q,e)=q` かつ `W(q,e)≥0`。表現等式を含めるので、短い chain の affine span の外まで誤って領域へ入れない。閉性、全領域被覆、overlap 上の補正式一致を全て証明し、実際の有限閉集合の貼り合わせで `R` を構成する。 |
| Step 6 | `interpolated_correction_sign_support` が chain 上の符号と全行比較から最大化子集合等式を導く。座標行の符号から support 保存を導き、ゼロ誤差時は元の重心表示への復元で正規化を導く。 |

sign pattern の内部型は全 1 行も含むが、simplex 上の非空 strict cell ではその符号が
常に正であるため、原稿の arrangement に実質的な追加超平面はない。
原稿の証明途中の `θr_G ≤ 1/2` への半径縮小は完成コードで別途主張していない。
定理の仮定 `C_Gκ ≤ 1/2` は保持され、必要な幾何近傍と相対評価は既に得られるため、
この途中の追加縮小を省くことによる主張の欠落はない。

## 検証と限界

`scripts/direct_correction_audit.lean` は実際の target 定義を出力し、完成補正定理、
零集合測度、幾何近傍、Gram 連続性、overlap、貼り合わせ、符号・支持補題の
再帰的公理依存を確認した。実行 exit 0。
`logs/direct-correction-independent-audit.log` の全 8 項目は
`[propext, Classical.choice, Quot.sound]` のみで、`sorryAx`・追加公理はない。

これは Direct Belief Correction の幾何部分の完成を確認する監査であり、
補正分布を有限ゲームの追加状態・型と common prior で実現する actuator / realization、
全均衡の極限条件、PDE 比較を完成したという意味ではない。
