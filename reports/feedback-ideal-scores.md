# 実際の time-agent に対する理想利得分子

対象は唯一の原稿 `260908main5.tex` の 1440–1483 行、特に `eq:good_feedback_numerator` と Stage 3 である。原稿は変更していない。この報告は `KM/FeedbackIdealScores.lean` の作成者による定式化確認であり、別担当者による独立監査とは区別する。

## 証明した数学

有限 time-agent の型・共通事前分布・行動戦略空間は、既存の `TimeAgentFeedback` の実際のものを使う。型の周辺確率は

\[
p_i(t)=\sum_{t_{-i}}P(t,t_{-i})>0
\]

であり、正値性を仮定として追加せず `commonPrior_positive_marginal` から得る。対戦相手の信念 `opponentBelief` は、元の共通事前分布の下で各相手の行動確率の積を条件付き期待した、\(A_{-i}\) 上の共同分布である。相手の行動が無条件に独立であるとは仮定しない。

良い型集合を \(S\)、固定補正質量を \(\lambda\)、補正分布を \(r_c(x)\)、基準行動を \(a_i^0\) として、`idealScores` は次の一つのベクトルを定義する。

\[
H(x,i,t,a)=p_i(t)
\begin{cases}
G_iq_i(t,x)_a+\lambda G_ir_{i,t}(x)_a,&t\in S,\\
w_i(t,x)_a-w_i(t,x)_{a_i^0},&t\notin S.
\end{cases}
\]

ここで \(w\) は実際の `feedback V ν η` であり、正則化項は \(-2\eta x_{i,t,a}\) のままである。評価ベクトルを候補戦略で固定して行動を比較する。

`evaluateBelief_mixture` と `idealScores_good_normalization` は、

\[
H_a=p_i(t)(1+\lambda)
 G_i\frac{q_i+\lambda r_i}{1+\lambda}\bigg|_a
\]

を実証する。`idealScores_max_iff` は、補正の厳密な最大化集合一致を明示入力とする局所補題である。正数 \(p_i(t)(1+\lambda)\) の乗算、または正数 \(p_i(t)\) の乗算と共通定数の減算により、

\[
\forall b\ H_b\le H_a\quad\Longleftrightarrow\quad
\forall b\ w_b\le w_a
\]

を得る。弱不等号を保っているので全ての同順位が含まれる。`idealScores_continuous` は \(H\) の全座標の連続性を、有限和、実際の条件付き共同信念の連続性、実際の feedback の連続性から証明する。

`generic_fixed_extension_ideal_scores` は、上記局所補題の補正存在・連続性・最大化集合一致を未証明入力として残さない。ゲーム \(g\notin Z\) と基準行動だけから、既に証明済みの `generic_fixed_extension_good_type_corrections` を使用し、次の順序で選ぶ。

1. \(g\) から \(\kappa_0,C,V,L\) を選ぶ。\(V\) は実際の滑らかなコンパクト台の利得拡張であり、単体上で元の利得多項式に等しい。
2. 任意の有限 \(N>0\)、\(\nu,\eta\ge0\)、\(s>0\)、\(s+2\eta<\kappa_0\) に対し、\(\lambda=2C(s+2\eta)\in(0,1]\) と実際の \(S=\mathrm{goodSet}(L,\nu,s)\) を固定する。
3. すべての良い型に対し、同じ \(\lambda\) を使う連続な共同分布 \(r_c:\Sigma\to\Delta(A_{-i})\) を選ぶ。元の信念のゼロ座標は保持される。選択は \(\exists r\,\forall x\) であり、戦略ごとに別の不連続な分布を選ぶ量化ではない。
4. 各固定型の連続な feedback をコンパクトな \(\Sigma\) 上で評価し、\(M_c>1+\sup_{x,a}|w_a-w_{a_i^0}|\) と連続な \(q_{c,a}(x)\in(0,1)\) を `exists_bad_type_targets` から構成する。\(2M_c(q_{c,a}-1/2)=w_a-w_{a_i^0}\) は厳密等式である。\(M_c\) は型ごとに選ぶ原稿の範囲であり、いずれも actuator の精度選択より前に固定される。

悪い型では補正分布を使用しないが、Lean の関数を全型に定義するため、この型での \(r\) は単に元の信念とした。これにより悪い型に補正存在を要求することはない。二値 target も全型に構成しているが、実装で必要なのは悪い型・非基準行動だけである。

## 範囲と未接続部分

この結果は任意の有限プレーヤー集合に対する、主定理で使用する実際の time-agent という特殊形である。各行動集合の非空性しか必要としないため、本文の全行動集合が二点以上という仮定の下でもそのまま適用できる。一般の任意型空間・任意連続 feedback に対する実装命題全体を証明したという主張はしない。主定理で用いる \(s>0\) の範囲なので、Stage 2 の一般命題にある \(\kappa=0\) の別分岐の検証とも区別する。

これは理想的な利得分子の構成であり、まだ全ブロックを一つの elaboration に配置した証明ではない。正常型の全追加状態での利得の完全一致、helper の誘因、出力分布の全 BNE における一様近似、状態質量、正規化係数との結線は別工程である。実際の elaboration の分子がこの \(H\) を一様近似すると証明できれば、`ActualImplementationLimit` の `H`、`hH`、`hmax` にそれぞれ本定義、連続性、最大化集合一致を渡せる。近似自体を本定理の完成部分へ隠していない。

原稿の数学を修正した箇所はない。有限型の補正を同時選択する補助議論と、全型に便宜的に定義を延長する処理を明示した。

## 実行記録

固定された Lean 4.24.0 / Mathlib 環境で `lake build KM.FeedbackIdealScores` を実行した。最終版の `logs/feedback-ideal-scores-build4.log` は 7406 jobs、exit 0。`idealScores_good_normalization`、`idealScores_max_iff`、`actual_bad_type_targets`、`generic_fixed_extension_ideal_scores` の推移的公理依存はすべて `[propext, Classical.choice, Quot.sound]` のみである。

最初の失敗は有限和の書き換え方向、次の失敗は \(\infty\) 記法のスコープの不足だった。失敗ログの部分的な `sorryAx` 出力はパーサーエラー後の回復処理であり、成功ログと区別する。最終成功宣言に `sorry`、独自公理、補正存在を要求する型クラスや構造体はない。

`lake env lean checks/FeedbackIdealScores.lean` も exit 0。`logs/feedback-ideal-scores-audit.log` に `idealScores` の定義全文、最終定理の全入力・出力の型、公理依存を出力した。補助定理 `idealScores_continuous` と `idealScores_bad_encoding` も標準三公理のみである。
