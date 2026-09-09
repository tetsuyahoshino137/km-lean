# 実際の有限 elaboration 列と全 BNE の分子近似

`KM/FeedbackRealization.lean` は、原稿 `prop:feedback_realization` の主定理に必要な特殊形を、actual time-agent の元タイプ・元事前分布について構成する。対象は原稿 221–286 行、1438–1503 行および n 人版の質量会計である。これは作成者による意味の確認であり、独立監査とは区別する。

`exists_actual_feedback_realization` の入力は、固定した有限ノイズサイズ N、良いタイプ集合 S、正の補正質量 λ、連続な共同補正分布 r、悪いタイプの二値 target q とその厳密な符号化式、および固定した g,V,ν,η,M である。難しい BNE 近似の仮定は入力に置かない。r,q の存在と max-set の意味は `FeedbackIdealScores.generic_fixed_extension_ideal_scores` が前段で構成する。

結論は一つのゲーム列 E_l、実際の元タイプの単射 ι_l、非負の追加質量比 Λ_l と残余質量 τ_l、数値誤差 err_l の存在である。各 E_l は有限で BNE が存在する。元状態の事前分布は厳密に P(t)/(1+Λ_l) となり、すべての良い元タイプは、元状態と追加状態を含む全状態・全行動において g を受け取る。

質量比は Λ_l=B+τ_l に等しい。B は良いタイプに一つずつ付ける λP_i(t) の出力質量と、悪いタイプの非基準行動ごとの P_i(t) の出力質量を合計した固定値である。消えるのは τ_l であり、固定した補正パラメータの下で Λ_l→0 とは主張しない。

実装精度は α_l=1/(l+1)、内部質量の上界も 1/(l+1) とする。有限個の全ブロックを同時に構成し、それらを共通事前分布を持つ単一の elaboration に結合する。ゲーム列を固定した後、その任意の l と任意の BNE σ について、全元タイプ・全行動に一様な評価

\[
\left|(1+\Lambda_l)\Pi_{E_l,i,t,a}(\sigma)-H_{i,t,a}(\sigma|_T)\right|
\le G\left(\frac1{l+1}+2B\frac1{l+1}\right)\to0
\]

を証明する。ここで Π は実際の E_l の正規化された事前分布を使う無条件分子であり、1+Λ_l によって共通正規化を打ち消す。G は固定した g,M の有限和から定める、元タイプの利得評価用の上界である。helper の利得を全ゲーム列で一様に抑える条件は課していない。任意の helper の無差別時の混合も、全 BNE の量化に含まれる。

`exists_noise_feedback_realization` は S を実際の good set、λ を 2C(s+2η) に特殊化し、実際のノイズ事前分布の good-event 評価から

\[
\Lambda_l\le 2nC(s+2\eta)+n(m-1)\frac{nL\nu\sqrt d}{s}+\tau_l
 =D\kappa+(K-1)\varepsilon_*+\tau_l
\]

を得る。K=1+n(m−1)、D=2nC、κ=s+2η、ε_*=nLν√d/s を保持する。m は各行動集合の大きさ以上の自然数を入力とし、主定理ではその正確な最大値を渡す。

この特殊形では s>0,η≥0 により κ>0、λ>0 となる。原稿の一般の有限 T,P,w に対する実装命題全体や κ=0 の分岐をこの宣言で検証したとは報告しない。主定理の必要範囲に制限した実際の構成である。原稿の修正は行っていない。

正式な実行は `lake build KM.FeedbackRealization`、ログ `logs/feedback-realization-build2.log`、exit 0、7510 jobs、対象モジュール 4.9 秒で完了した。独立した再読込検査 `lake env lean checks/FeedbackRealization.lean` も exit 0、ログは `logs/feedback-realization-audit.log`。この検査は二つの実現定理の完全な宣言型を出力し、主要な推移的依存先六つと併せて公理依存を出力した。八宣言すべて `[propext, Classical.choice, Quot.sound]` のみである。

最終宣言の仮定には `happrox`、全 BNE の出力 TV 近似、残余状態の質量評価、BNE の存在、構成済みゲーム列を仮定するフィールドはない。明示的な入力 r,q の連続性・確率性・符号化式は前段の構成定理から渡すものであり、本モジュール単独の仮定検査と、主定理でその入力が実際に閉じる検査を区別する。

実装上は、同じ有限集合の二つの列挙インスタンスが定義的に一致せず、TV の有限和と実ノイズの質量会計の同一視で型検査が失敗した。有限型のインスタンスが一意であることを用いた明示的な等式で修正した。これは列挙の違いの処理であり、数学的な内容・有限集合・分布を変更する操作ではない。失敗ログ `logs/feedback-realization-build1.log` は経過として保持し、最終成功と区別した。

検証した入力 TeX の SHA256 は `602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806`。最終 `KM/FeedbackRealization.lean` の SHA256 は `ad524c620cfe8c3bf7a298905a67a10433de5ed55216c9dd67aa14516eb712ec`。この記録時点の本モジュールの検証完了と、親の `MainProof` の全体検証の最終判定とは区別する。
