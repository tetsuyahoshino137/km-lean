# 数学的検証報告

## 判定

**一般の有限人数について、`thm:outcome_determinacy` と `thm:main` の証明が完成し、Leanの実行検証を通りました。**
`KM.mainTheoremStatement_proved` と `KM.corollaryStatement_proved` は、原稿の有限集合・全行動数2以上・同じZの補集合という仮定だけから結論を導きます。
難しい補題を公理、型クラス、構造体のfield、最終定理の仮定に残していません。
MainProofの成功ログは `logs/main-proof-build3.log`（exit 0、7608 jobs）。最終3宣言の推移的公理は標準の `propext`, `Classical.choice`, `Quot.sound` のみです。
第18回統合監査もexit 0（7612 jobs、3,138定理・標準三公理のみ）で終了しました。詳細は [verification.md](verification.md)、独立した宣言照合は [main-proof-declaration-semantic-audit.md](main-proof-declaration-semantic-audit.md) に記録します。

同じ一つの有限ε-elaboration Eが、**全BNEの全組**について働きます。BNEの存在を同時に証明し、全状態の行動分布の距離集合について実際の上限がρ未満となります。
任意の有限人数を扱い、高々一人（空集合を含む）の枝は実complete-information elaborationで別に証明しました。
二人だけへの限定や、一行動プレーヤーを許す別の一般化へ変更していません。

唯一の基準原稿は指定された `260908main5.tex`。
SHA-256は `602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806`。
本文・補助ファイル・同期参照資料は変更していません。原稿内のコメントを作業指示として実行していません。

## 数学的に何が証明されたか

### モデル、例外集合、均衡存在

`Elaboration` は元のプレーヤー集合と行動集合を保ち、可算タイプ、共通事前、各タイプの正周辺、
当該elaboration内部の利得有界性を要求します。BNEは各タイプ・各支持行動についての最適反応条件です。
`IsNormal` は、そのタイプが現れる全正確率状態・全行動プロファイルで元の利得と一致する条件です。
追加状態も含みます。全状態上の行動分布が確率分布になることと、期待利得の絶対収束を証明しました。

例外集合Zは、原稿の行ラベル付き行列・行列式・恒等的に零の多項式の除外を保持しています。
相手の列添字は全相手の完全な行動プロファイルです。単に補正可能なゲームをgenericと定義していません。
多変数多項式の零集合のLebesgue零性を帰納法とFubiniで証明し、元の全利得空間でZが零集合であることまで閉じました。

**一般の有限elaborationのBNE存在も閉じました。**
有限個のplayer-type戦略座標上でNashの連続改善写像を作り、固定点が支持最適反応条件を満たすことを証明。
公開されたBrouwerのLean証明を版固定で移植し、依存先も実行検査したうえで適用しています。
結論は元のEにおけるBNE存在です。プレーヤーを増やした別のゲームの存在定理ではありません。

### Direct Belief Correction

`lem:isotopy`の全命題を`KM.Geometry.directBeliefCorrectionStatement_proved`で証明しました。
原稿の行列式による例外集合を保ち、共通のκ₀,Cを選び、許された固定補正質量λについて
全(q,b)で共同連続な確率分布Rを構成しました。支持条件、誤差ゼロでの恒等性、
同順位を含む最適反応集合の厳密な一致も結論に含みます。未証明な補正存在を仮定していません。

必要なセル複体の被覆は、境界への射線と頂点数の帰納法による短いface-chainで証明しました。
重みはGram行列から取り、鎖どうしの重なりでは任意の頂点値の補間が一致することを証明。
有限閉集合上の貼り合わせによって単一のRを得ました。これは原稿と同じ補題に対する別の証明であり、
一般の任意多面体複体についての重心細分定理全体を証明したという主張ではありません。
詳細は`geometry.md`に記録しています。

### 実際の有限ゲームによる実装

任意有限人数について、既存プレーヤーの追加タイプだけを使うprobeとclipped-affine networkを一つの実有限Eに配置し、すべてのBNEに対する回路評価を証明しました。受取人自身の戦略座標もprobeで読みます。任意連続スカラー関数の一様近似では、式とその誤差伝播を固定してから共通Qと内部質量を選びます。normalityは全追加状態・全行動を含みます。

共通output labelの数値的な実装も、任意人数の相関した完全相手プロファイルについて、全helper tie混合を許すTV上界 `2Kγ+3K/Θ` まで証明済みです。Kはこのlabel計算ではプロファイル数−1を表し、主定理のrealizationKとは別の局所添字です。実際のquantile追加ゲームから全flags/final typesのBR条件を導き、同じ一つの有限E・任意相関target・任意α,τに対する全BNEの近似を `QuantileActuator.exists_uniform_actuator` で閉じました。元タイプ埋め込みの単射性、全状態normality、BNE存在、原事前分布と出力質量の正確な式を同時に得ています。詳細は `quantile-actuator.md`。

複数の構成要素の元タイプを共有し、helperだけを私有化した合併も構成しました。合併した一つのBNEが全構成要素へ同時に制限でき、raw正規化定数は原稿の追加質量式に一致します（`finite-component-merge.md`）。良い型・悪い型の理想分子の連続性と正確なBR集合の一致をgeneric gから構成し、全出力blockを合併した実際のgood/bad payoff tableから、全BNEに一様な分子誤差 `G(τ+2P_out α)` を証明しました（`feedback-merged-payoff.md`）。

実装(c)の極限部分は、実E_lの任意BNE列を元タイプへ制限し、その任意部分列の任意極限を扱う形で接続しました。元タイプの埋め込み、正規化、全状態normality、連続な理想評価、正確なBR集合同値、全BNE一様分子近似をすべて実構成から供給しました。`FeedbackRealization.exists_noise_feedback_realization` が一つの実有限ゲーム列を返し、最終証明がこれを極限・完結定理へ渡します。未証明の実装命題を入力にはしていません。詳細は`feedback-realization.md`。

### PDEと有限ノイズ比較

主定理で実際に選ぶsmooth compactなcutoff初期値について、同じ一つの全時間mild解の存在・一意性を証明し、その実際の空間二階微分、全空間/時間Holder評価、端点も含む古典的PDEへ接続しました。全0<β<1について、u,Du,D²u,u_tの有界性、D²u/u_tの空間β・時間β/2 Holder評価が結論です。drift fは有界・global Lipschitzだけで、微分していません。未証明のPDE解や正則性fieldは最終存在定理の入力にありません。

ここで証明したPDE存在は、主定理に必要なsmooth compact初期値の特殊形です。原稿の非compactなsmooth bounded-derivatives初期値全体の補題を完証したとはしません。熱核の任意j≥1という一般式についても、主定理で用いるj=1,2,3を形式化しています。詳細は`parabolic-classical.md`、`heat-holder-bootstrap.md`。

元のプレーヤー・行動座標との等長同型、およびu(t)からv(t)=u(1−t)への時間反転を実微分・MathlibのLaplacianで証明しました。実際のfair-bit有限過程における任意prefix依存制御の比較と接続し、固定したV,ν,ηから、全feedback集合のTV半径と直径の0収束、および任意ρに対するN選択を、PDEの未証明入力なしで得ました。単にMarkov制御を比較した結果ではありません。原稿の任意filtered probability space全体の補題ではなく、主定理に必要な有限fair-bitの全履歴制御の場合を証明しています。詳細は`parabolic-transport.md`、`feedback-asymptotics.md`。

### 有限確率、正則化、仕上げ

固定Nからfair-bitノイズ経路、一様独立日付、prefixタイプを定義し、そのpushforwardとしてP_Nを実構成。
全prefixの正周辺を証明し、actual priorの条件付き相手行動評価を
`E[∏_{j≠i} Z_j(c_j) | prefix]` に同一視しました。積は期待値の内部に残り、相関を落としていません。

実際のfair-bitノイズについて条件付き平均ゼロ、単位共分散、E||W_N||²=d、任意のprefix依存制御との
直交性を証明しました。同じprior上で戦略に依存しないgood typesを定義し、tower・Markov・Cauchy–Schwarzから
全員goodとなる確率≥1−nLν√d/sを導いています。
実際のZ、X_N、有限feedback評価を作り、連続なVに対するfeedback均衡の存在と、μ_Nの確率性・連続性も証明しました。
さらにVのLipschitz性と原稿の条件付き積の恒等式を適用し、全good type・全strategyについて
actual ||w−Gq||∞≤s+2ηまで接続しました。V,Lの選択はN,ν,η,sより先です。
さらに全時刻のX_kとY_kを実際のprefix期待値から定義し、終端条件、forward–backward再帰、
feedback均衡でのx=f(Y)を接続しました。全prefix履歴への依存を許しています。

正則化最適反応は、固定した評価Yに対する最大化として定義しています。
支持条件、変分不等式、`x=f(Y)` の同値、係数2η、Euclidean射影の特徴づけと
`1/(2η)`-Lipschitz評価を証明しました。Yの戦略依存性を微分していません。

固定Nでのコンパクト性による一様化を証明しました。
任意の均衡列の集積点条件から、十分大きいすべての実装指数で、そのE_lの**すべてのBNE**の制限が
feedback集合の近傍に入る結論を導きます。反例部分列に選ばれなかった指数へBNEを補う議論も含みます。
その補充に必要な有限BNE存在は既に証明したものを使います。

全状態の分布の分解 `μ_E=(μ_original+χ)/(1+Λ)` と
`TV(μ_E,μ_original)≤Λ/(1+Λ)≤Λ` はΛ=0を含めて証明しました。
仕上げは同じ一つのE_lについて `sSup≤7ρ/8<ρ` を結論します。
各均衡対ごとの厳密不等式だけに弱めていません。
消失を仮定するのはτ_lであり、固定した摂動パラメータの下でΛ_l→0とはしていません。

## 最終接続と、主結果に不要な未形式化部分

最終証明ではgからκ₀,C,V,Lを選び、与えられたε,ρに対して `(s,η) → ν → N → l` の順に選びます。
その同じV,L,Cを全段階で使い、固定Nのr,M,qを補正定理から取り、実ゲーム列の全BNE評価を適用します。
実priorとgood-eventの確率から `Λ_l≤D(s+2η)+(K−1)ε_*+τ_l` を証明し、正常性、全outcomeの分解、極限条件を供給しました。
`K=1+n(m−1)`、`D=2nC`、`ε_*=nLν√d/s` を保ち、mは最大行動数です。消失するのは残余質量τ_lです。

中間定理 `actual_time_agent_completion_from_uniform_numerators` にはhapprox等の明示入力がありますが、最終 `MainProof` はそれらをすべて既に証明した実構成から渡します。
主定理・系の推移的依存に未証明の数学的義務は残っていません。原稿の一般形全体を形式化していない補題は次のように区別します。

- PDEは主定理で構成するsmooth compact初期値、有限ノイズ比較は実fair-bit情報構造の全履歴制御について閉じています。非compact初期値や任意filtered probability spaceの一般補題全体は未形式化です。
- feedback realizationは主定理の実prefixタイプ・実prior・共通good set・正のκに必要な形を証明しました。任意の異なるタイプ集合・prior・S_iを一度に量化した一般命題、κ=0の分岐、主結果に使わない(d)全体は未形式化です。
- 幾何の一般多面体・一般複体補題は必要なsign-cellの特殊形で証明しました。これを使うDirect Belief Correctionの全命題は証明済みです。

詳細な範囲は [verified-scope.md](verified-scope.md)、各ラベルの対応は [dependencies.md](dependencies.md) にあります。

## 原稿との対応と修正の区別

原稿139行の系の証明末尾の `thm:main` への自己参照は、主定理 `thm:outcome_determinacy` への
参照誤りとして記録しました。Leanの依存は主定理→系の一方向で、循環はありません。
主結果の証明で、それ以外に原稿の数学を修正する必要があると確定した箇所はありません。
これは未検証の箇所が正しいことの保証ではありません。

通常の省略を埋めた議論と、正則化・凸包・回路近似等の別証明は [issues.md](issues.md) に区別して記録。
重要な定義・宣言を別担当が数式へ戻して照合した結果は [semantic-audit.md](semantic-audit.md) にあります。
この人間可読な意味照合自体は、TeXとLeanの意味同値を機械的に証明したものではありません。

主定理に不要なremark・説明例・実装(d)等は、特記された部分を除き検証対象の完了に含めていません。
