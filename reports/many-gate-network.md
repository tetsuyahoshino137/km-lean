# 任意有限人数の実ゲート回路

参照した原稿は `paper/260908main5.tex`。作業開始時に `app:many_implementation` 行1525–1545を読み、既存二人のgate式 `eq:gate` 行1352–1355・`eq:clipped_gate` 行1360–1365・feedforward説明行1367と照合した。原稿、PaperStyle、Reference、旧版は変更していない。

## 完成した定理

`KM.ManyGateNetwork.exists_small_network` (`KM/ManyGateRealization.lean`) は、任意の有限プレーヤー集合 I、有限行動集合 A_i、有限元タイプ集合 O_i、元prior p、正の元周辺、相異なる既存二人 R,C、各hostの異なる指定二行動、有限実係数表 N、元recipient O_R、指定出力node、任意varpi>0とτ>0から、actual `Elaboration I A` を構成する。Iを拡張しない。

同じ実ゲームについて、次をすべて保証する。

1. 有限性、全タイプの正の周辺確率、ゲーム内での利得有界性。
2. 全i、全元タイプt∈O_iの厳密なnormality。元状態・直接read・outputを含む、当該タイプのすべての支持状態で利得がg_iそのものである。
3. 元状態のpriorはp(t)/W、指定output状態はvarpi/W、全read/internal原子のprior合計はa*r/W。a*r<τを満たす正rを実際に選ぶ。
4. Actual BNEが存在する。
5. Actual全BNEにおいて全nodeのhigh確率は実再帰関数 `Specification.eval` と一致する。全outputのunused行動は確率0であり、別定理 `every_bne_output_low` でlow確率は1−evalとなる。
6. 各unused位置のfresh fillerは、指定された元行動を確率1で選ぶ。`ManyGateInterfaces.every_bne_every_filler_committed` は実際の型空間に存在するすべてのfillerラベルについてこの結論を与える。

最終importは `KM.ManyGateInterfaces`。このimportから下記全moduleへ到達する。

## 実構成

入力キーは `Source O R = Σ j : {j : I // j≠R}, O_j`。一つのsource sについて各b∈A_owner(s)の係数を持つ。したがってCの元タイプだけでなく、R以外の任意の元プレーヤーの任意の行動座標を直接readできる。読取利得は `input n s (a owner(s))/r` であり、一つの原子でその元タイプの全行動座標の線形和を実現する。

原子は元profile `Π_i O_i`、read `(node,source)`、全controller/output組 `(n,j)`、一つの指定outputからなる。全組の対角はinternal、非対角はread。未来j≥nのread係数は定義で0。追加原子数は `a=M*card(Source O R)+M*M`。各read/internal raw massはr、指定output raw massはvarpiであり、W=1+a*r+varpi。r=τ/(2(a+1))で補助raw総量をτ未満にする。

各追加状態では有効な二人だけをoriginal/helperに置き、残るすべての位置にその状態固有のfillerラベルを置く。raw型はoriginal、node、fillerタグの和。実際の型空間は有限観測写像の像であり、到達しないダミータイプを持たない。元周辺が正であることと全追加原子が正であることから、観測されるすべての型に正の周辺を構成した。`positiveOriginalMarginals_iff` は使用した支持点形式の仮定が通常の `0 < typeMarginal I p i t` と同値であることも証明する。

`rawObserve_injective` は、元状態、異なるsourceを読む状態、internal/readgate、outputの全組合せを区別する。`filler_tag_unique` はfillerラベルがその状態にしか出ないことを証明する。`read_fills_unused`、`pair_fills_unused`、`output_fills_unused` はunused位置が確かにfillerになることを明示する。

原稿行1525に沿ってfillerの指定行動の利得は1、他行動は0。実際の期待利得分子はその唯一の正原子の確率にこの指示関数を掛けたものになり、全BNEで指定行動確率1が従う。全利得表は有限状態・有限行動上の有限実数であり、内部有界性はFiniteStateBuilderの証明から得る。

## 全ゲートの検証

`ManyGateExpectations` は任意strategyで、全相手の積分布から一つのread座標の周辺だけを取り出す。すべての他プレーヤーの混合は積和が1になることで消える。fillerが純粋であることはこの計算の仮定にしていない。

`ManyGateNumerators` はactual有限Eの型別期待利得分子を全原子へ引き戻し、型の観測条件で実際に足し合わせる。結果は

- controller high: `(affineInput−z_n)/W`、low:0、unused:`−(card Source+M)r/W`。
- output high:`(y_n−1/2)/W`、low:0、unused:`−r/W`。

そのため既存のactual BNEの二行動最適反応定理を適用でき、`every_bne_gate` が全nodeで正確なclipped affine式を与える。`Specification.eval` はnode番号を減少させる整礎再帰として定義され、方程式の一意性と結合して `every_bne_evaluates` を得る。ゲートの利得式、normality、均衡存在、filler commitment、評価結果を新たなstructure fieldや仮定に隠していない。

## 原稿との関係と限界

- **通常の省略の形式化**: 行1525のfresh filler・唯一状態・commitment・利得有界性・任意混合下の計算、行1543の元タイプ利得との非干渉、全nodeの同時配置と全prior総和。
- **別実装**: 原稿行1527は第三プレーヤーの入力にもprobeを使うが、R以外のプレーヤーはR-controllerと直接同席できるため直接readした。同じ係数期待値とnormalityを証明しており、controller自身の行動をreadする誤りはない。
- **別列挙**: 二人版と同じ全node-pair gridを使い、余分な係数0原子もすべてmassに計上する。定数項はinternal high利得へ加える。原稿の存在主張と同じインセンティブを実現する。
- **誤り**: 今回担当した原稿範囲で新たな誤りは発見していない。
- **未解決・対象外**: R自身の元行動座標のprobe、任意Exprから有限係数表へのコンパイル、複数actuator/probe等の同時合成、共通labelによる相関分布のquantile最終段階（行1529–1539）、ActuatorStatement全体。今回の一般人数gate networkの完成をこれらの完成と扱わない。
- **ライブラリ障害**: この完成範囲に残る障害はない。

## 検証ファイル

`TrimmedFiniteStateBuilder.lean`、`ManyGateLayout.lean`、`ManyGateConstruction.lean`、`ManyGateExpectations.lean`、`ManyGateNumerators.lean`、`ManyGateEquilibrium.lean`、`ManyGateEvaluation.lean`、`ManyGateFillers.lean`、`ManyGateRealization.lean`、`ManyGateInterfaces.lean` の10新規moduleをLean 4.24.0 / Mathlib v4.24.0で実行コンパイル成功。

最終 `exists_small_network`、`every_bne_evaluates`、`every_bne_output_low`、`every_bne_every_filler_committed` の再帰 `#print axioms` は標準の `[propext, Classical.choice, Quot.sound]` のみ。sorry/admit/未証明axiomなし。既存二人版を含め以前のmoduleは変更していない。
