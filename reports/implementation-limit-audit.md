# 実装命題 (c) の極限移行：独立意味監査

監査者は `FeedbackImplementationLimit.lean`、`ActualImplementationLimit.lean` の著者とは別の担当エージェントである。宣言・証明と、直接依存する `BestResponseLimit`、`HelperIncentives`、`Model`、`TimeAgentFeedback` の定義を読み、唯一原稿 `260908main5.tex` の221–286行、とくに272行の (c)、1494–1503行の Stage 5 と照合した。コード・原稿は変更していない。

## 数式への逆翻訳

`OriginalStrategy` は固定の有限集合の各 player–original-type 座標に一つずつ混合行動を置いた単体の積 Σ である。指定写像 ι_l,i:T_i→Types_i(E_l) に対し、`originalRestriction` は実際の elaboration 戦略を `x_i(a|t_i)=σ_i(a|ι_l,i(t_i))` によって評価する。確率分布性は元の実際の戦略から証明される。

`every_bne_subsequence_limit`（FeedbackImplementationLimit 70–93行）の内容は次の条件付き命題である。E_l、ι_l、scale_l>0、err_l→0、座標ごとに連続な H:Σ→∏_{i,t_i}ℝ^{A_i} を与え、

`∀l ∀σ∈BNE(E_l) ∀(i,t_i,a), |scale_l · numerator_E_l(σ,i,ι_l,i(t_i),a) − H(restriction_l σ)_(i,t_i,a)| ≤ err_l`

および、すべての x,i,t_i で `argmax H_(i,t_i)(x)=argmax w_(i,t_i)(x)` を仮定する。そのとき、**任意の**全指数にわたる均衡選択 σ_l、**任意の**狭義増加部分列 φ、**任意の**極限 x（restriction_(φ(n)) σ_(φ(n))→x）に対し、x の各座標の支持は w(x) の最大化行動集合に含まれる。

`actual_time_agent_limits_of_uniform_numerators`（ActualImplementationLimit 12–32行）は w を実際の time-agent feedback に設定する。そこでは評価は候補戦略 x で固定され、`E[V(X_N(x))|prefix]−2ηx_(i,t_i)` を行動について比較する。候補戦略依存性を微分した別の最適化条件に変えていない。

## 確認した点

- 量化は「都合のよい一つの均衡列・部分列」ではない。σ、各σ_lがBNEである証明、φ、StrictMono φ、x、収束証明のすべてが任意の入力である。したがって原稿 (c) の任意選択とすべての部分列極限を保持する。
- `happrox` は全 l、全 BNE、全 original-type/action に共通の err_l を要求する。helper の無差別時の混合を除外する条件はなく、任意の許された helper 混合を含む全 BNE に一様である。この一様近似自体は難しい構成入力として明示されている。
- `H` は全戦略座標を引数に取る。受取人自身の座標を取り除いていない。座標連続性 `hH` は有限積で必要な連続性を与える。
- `hmax` は各行動 a について「すべての b に対し H_b≤H_a」と「すべての b に対し w_b≤w_a」の同値であり、同順位を含む最大化集合の厳密な一致である。この同値は構成から証明すべき入力であり、本補題はそれを証明したとはしていない。
- 実際の BNE の条件付き利得から分子への移行は、Elaboration に備わる各タイプの正の周辺確率を使った `interimPayoff_le_iff_numerator_le` による。さらに正 scale_l を掛けて比較を保つ。実モデルの numerator は正規化済み共通事前分布を用いるので、原稿 Stage 5 の raw mass による Π^l と一致させる典型的な scale は 1+Λ_l である。その具体的な等式は本補題にはなく、`happrox` を具体構成から充足するときに証明する必要がある。scale_l の収束や Λ_l→0 は仮定していない。
- 極限のある行動の確率が正なら、部分列上でも十分大きい指数で正であることを、実際の収束から導いている。BNE の弱不等式を極限へ移し、その後 `hmax` を使う。支持・順位を取り違えていない。

## ι に関する限定

**現在の宣言では ι は任意の写像であり、単射性や「構成が持つ canonical original inclusion との等式」は形式的な入力条件ではない。** ただし同じ ι が restriction、実際の payoff numerator、収束列のすべてに一貫して使われているため、この汎用条件付き命題自体は正しい。

原稿の `T_i ⊆ T_l,i`（243行）との対応を完成させるには、具体的な E_l の構成で original-type inclusion を実際に定義し、それを ι として渡し、元のタイプがその像により正しく保持されることを確認する必要がある。「originalRestriction」という名前だけで任意写像を原稿の元タイプ包含と同一視してはならない。これは具体構成への接続の未完部分であり、極限補題の数学的誤りではない。

## この補題が証明していないこと

E_l の有限構成、normality、original prior の保持、added mass の定数と収束残余、全 BNE 一様近似 `happrox`、補正による最大化集合一致 `hmax` は未充足の明示的入力である。BNE の存在や Σ のコンパクト性もこの極限補題で証明してはいない。有限 BNE 存在・有限戦略空間のコンパクト性は既存の別結果と接続し、未選択指数にも均衡を補う一様近接の議論に用いる必要がある。現在の結論は収束する任意部分列を処理する部分であり、実装命題 (a)–(d) 全体や actuator の完成ではない。ファイル冒頭の限定もこれと整合している。

原稿と照合した範囲では、極限・支持の論理および量化に誤りは見つからなかった。上記 ι の接続義務と未充足入力を守る限り、原稿 Stage 5 の適切な条件付き形式化である。

## 実行確認

独立に `lake build KM.ActualImplementationLimit` を実行。確認ログは `logs/implementation-limit-independent-audit.log`。主要宣言の公理依存も同ログに出力される。過去の失敗ログを成功の根拠にはしていない。

結果は7371 jobs、終了コード0。`numerator_limit_of_uniform_approximation`、`every_bne_subsequence_limit`、`actual_time_agent_limits_of_uniform_numerators` の依存は `propext, Classical.choice, Quot.sound` のみであった。ただし上記の数学的入力の充足は公理検査とは別である。
