# 全時間の古典 PDE 解：主定理に必要な初期値の特殊形

`KM.ParabolicClassicalExistence.exists_global_classical_mildSolution` を実際にビルドし、標準基礎公理以外への依存がないことを確認した。これは原稿 `lem:parabolic`、付録1555–1662行のうち、初期値が滑らかでコンパクト台を持つ場合の完証である。主定理で構成する利得の cutoff はこの場合に該当する。原稿の「すべての微分が有界かつ一様連続な任意の滑らかな初期値」という、より広い一般性全体を完証したとはしない。

## 最終定理の入力と結論

入力は有限次元 d、ν>0、有界で大域 Lipschitz な実際の drift f、実際に有界一様 C¹ の初期関数 u₀、その値の滑らかさとコンパクト台である。熱評価、PDE 解、Hölder 正則性、固定点、補助構造による正則性 certificate を入力としていない。

結論は同じ一つの `u ∈ C([0,1]; C¹_b,uc)` の存在であり、以下を同時に満たす。

- 原稿の実際のガウス熱作用素を用いた mild 方程式。
- 初期値 u(0)=u₀。
- すべての時刻での実際の空間 C² 性。
- 閉区間内の実際の時間微分 `u_t=(ν²/2)Δu+Du[f(u)]`。端点は片側微分を意味する `HasDerivWithinAt`、内点では両側の `HasDerivAt` を導ける。
- 任意の 0<β<1 について、すべての時刻・空間点に共通な有限 C≥0 が存在し、u、Du、D²u、u_t の全空間上界、D²u と u_t の空間 β-Hölder 評価、D²u、u_t、Du、u の時間 β/2-Hölder 評価を満たす。
- 同じ初期値を持つ任意の連続 C¹ mild 解 w は w=u。比較相手 w に追加的な C² 性、Hölder 評価、構成した定数 C の上界は要求していない。

`GlobalParabolicBounds` は上記の実際の微分の評価を集約する**結論の述語**である。未証明の性質を入力フィールドに移したものではない。`parabolicTimeVector` は Hessian の trace と `Du f(u)` の明示式であり、`parabolicTimeVector_eq` が Mathlib の実際のラプラシアンとの一致を証明する。`boundedC1_gradient_eq_fderiv` が保存された勾配成分を実際の Fréchet 微分と同定している。

## 依存の閉じ方

局所固定点、実際の Duhamel 積分、Volterra 勾配上界、有限回の延長、全区間一意性を先行工程で閉じた。親担当・有限解析担当の空間 Hessian 正則性と時間 Hölder 評価を用い、条件付きだった `MildClassical` の実際の C² 性、Hessian の全空間有界・一様連続性、時間連続性の入力をすべて充足した。

本担当ではガウス生成作用素の全空間一様極限、Duhamel の縮む時間積分の微分、再出発恒等式、右微分から古典微分への FTC、および時間微分の全評価を証明・接続した。f の微分は使用せず、係数 ν²/2 と非線形項の符号を保持した。現定理は時間反転前の forward 方程式である。原稿の terminal 方程式への時間反転とゲームの座標空間への移送は別担当が接続する。

## 実行と公理・仮定の検査

- `lake build KM.MildTimeVectorRegularity`：`logs/mild-time-vector-regularity-build.log`、7422 jobs、終了コード0。
- `lake build KM.ParabolicClassicalExistence`：`logs/parabolic-classical-existence-build.log`、7426 jobs、終了コード0。
- `lake env lean checks/ParabolicFinal.lean`：`logs/parabolic-final-audit.log`。最終定理の全入力型と `GlobalParabolicBounds` の定義を出力し、定理の仮定そのものを確認した。
- 最終定理、actual classical 接続、一様 heat generator の `#print axioms` はいずれも `propext, Classical.choice, Quot.sound` のみ。
- 本工程の最終ソースには `sorry`、`admit`、独自 `axiom` はない。

この PDE の特殊形が閉じたことは、論文の outcome determinacy 主定理がすでに閉じたことを意味しない。有限 elaboration の構成・実装と、PDE／有限ノイズ比較を通した主定理への接続の完了は、全体報告で別途判断する。
