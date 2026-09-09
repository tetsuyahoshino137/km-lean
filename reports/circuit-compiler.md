# 式から実有限ゲート係数表へのコンパイル

最新原稿 `260908main5.tex` 行1383–1397（連続関数の近似と回路を先に選んでからprobe精度を選ぶ順序）、行1367–1381（feedforwardと自己入力）を読み直した。原稿は読取専用で変更していない。

`KM.Circuit.Expr` は実定数、入力、加算、実スカラー倍、clipからなる有限構文である。一般の加算・スカラー倍は[0,1]外の値を取るので、各中間演算をそのままclipする実装は元の式を保存しない。今回は、加算・スカラー倍を入力と既存clip値のアフィン係数へ展開する別実装を採った。

`CircuitLinearization.Expr.affine_expansion` は、任意の実入力x、任意の式eについて

`eval e = bias e + Σ_p inputCoefficient(e,p)*x_p + Σ_d nodeCoefficient(e,d)*clip(eval d)`

を厳密に証明する。clipに到達したときだけ対応するdの出力を読む。非零nodeCoefficientならdepth(d)<depth(e)を証明した。入力がcube内にあることや中間値の有界性を仮定しない。

`CircuitCompiler.Expr.compile` は全subexpressionの有限集合を作り、syntax depthと有限の同順位順序によって実際にFin Mへ順序同型で列挙する。各node dはclip(eval d)を格納する。有限列挙を簡潔にするため未使用のclip nodeを含むことがあるが、arithmeticの結果を読む際の誤clipはなく、すべての追加node/原子を後のmass会計に含める。

`Expr.compile_strictly_forward` は全非零wireが必ず先行nodeを向くことを証明する。`Expr.compile_eval` は具体的な再帰 `GateNetwork.Specification.eval` とすべてのnodeの値を同定し、`exists_compiled_network` は任意Exprから実有限係数表と指定出力indexを構成し、最終出力が全実入力でclip(eval e)に等しいことを保証する。

`CircuitManyInputs.toMany` は任意の有限実係数による入力置換を係数表へ実際に合成する。`compile_many_output` はその `ManyGateNetwork.Specification.eval` を元の式の評価と同定する。難しい入力評価をstructureの仮定にしていない。

`ProbeInputWeights` は全元座標をR自身とR以外へ分けた有限 `Coordinate O A R` に対し、具体的な入力係数を作る。R以外は当該元タイプの行動へのdelta係数、R自身はCのQ個probeへの平均係数1/Qである。`ProbeReadVector.every_bne_read_error` は実Eの全BNEで、全元座標の同時最大ノルム誤差が1/Q以下であると証明する。

`ProbeCompiledNetwork.every_bne_compiled_output` は、コンパイル、具体read係数、同一actual Eの全BNE incentivesを結合し、最終helper high確率が `clip(e.eval(readVector σ))` に厳密一致する。`every_bne_compiled_error` は、固定ExprのLipschitz定数Lに対して、全BNE・全probe tieで元戦略評価との差がL/Q以下となる。Mとノード間係数はExprから固定され、Qはその後で選べる。

原稿との分類：有限係数とforward順序の厳密化は通常の省略。アフィン演算を展開して中間encodingを省略するのは、全実入力の等式で裏づけた別実装である。Stone–Weierstrassのlatticeを使う既存 `CircuitApproximation` は原稿のBernstein経路とは異なるが、同じ必要近似を証明済みである。担当範囲に新たな原稿の誤りは発見していない。

ここまでの新規module `CircuitLinearization`、`CircuitCompiler`、`CircuitManyInputs`、`ProbeInputWeights`、`ProbeReadVector`、`ProbeCompiledNetwork` はLean 4.24.0 / Mathlib v4.24.0で実行compile成功。主要定理の再帰axiomsは標準 `[propext, Classical.choice, Quot.sound]` のみ。sorry/admit/未証明axiomはない。

共通quantile labelを使う多行動・相関出力、複数actuatorの同時合成、ActuatorStatement全体は、このコンパイラの結果だけでは未完成である。

## 実scalar Step 3までの結合

追加の `ProbeStrategyDomain` は、元の全混合戦略を座標表示した `strategyDomain O A R` を具体定義する。これは全座標0≤x≤1、Rの各元タイプの全行動確率和1、R以外の各元タイプの全行動確率和1という閉条件である。有限cubeの閉部分集合としてcompactを証明し、任意actual Eの任意strategyの `originalVector` が必ずこの領域に入ることを証明した。領域への所属を新たな仮定にしていない。

最終 `KM.ProbeNetwork.exists_uniform_scalar_network` (`ProbeScalarRealization`) は、この領域上の任意連続関数fで0≤f≤1、任意ε>0・τ>0、任意outputrawmass varpi>0から、Expr e、正整数Q、正rawmass ρを選び、実同一ゲームEについて以下を保証する。

1. Eは有限であり、全実元タイプは元ゲームgに対して厳密にnormal。
2. 元状態rawprior pは保持され、seed probe/read/internal/outputのpriorと単一W=1+aρ+varpiは既存の実構成どおり。全probeと全network read/internalを含むaρ<τ。
3. Actual BNEが存在する。
4. 全actual BNE σで、指定最終helperのhigh確率と `f(originalPoint σ)` の差が厳密にε未満。

ここでは `exists_robust_expression` によりExprとLを先に固定してからQを選び、さらにそのQに依存する全補助原子数を計上した後でρを選ぶ。全probeの任意tieについて同じ結論が成立する。

最終importは `KM.ProbeScalarRealization`。追加2moduleも実行compile成功し、`strategyDomain_compact`、`originalVector_mem`、`exists_uniform_scalar_network` の再帰axiomsは標準3のみ。これにより原稿Step 3の単一scalarを実ゲームへ実装する部分は閉じた。多出力・量子化ラベル・共通相関出力を含むActuator全体の完成はまだ主張していない。
