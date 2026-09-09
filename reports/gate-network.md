# 有限 clipped affine network の実ゲーム構成

参照は最新版 `260908main5.tex` のみ。特に `lem:actuator` Step 1、行 1349–1367、`eq:gate` 行 1352–1355、`eq:clipped_gate` 行 1360–1365 を対象とする。これは actuator 全体ではなく、既存二人上の任意有限 feedforward clipped affine network の構成を閉じた結果である。

## 完成した無条件構成

`KM.GateNetwork.exists_small_network` (`KM/GateNetworkRealization.lean:77`) は、有限の元タイプ S,T、元の確率 p、正の元周辺確率、既存の二人の行動集合 A,B とそれぞれ二つの異なる指定行動、任意の有限係数表 `Specification T B M`、元recipient、指定出力node、正の出力raw mass varpi、任意の τ>0 から、actual `Elaboration Bool (Actions A B)` を明示構成する。

結論は同じ実ゲームについて、有限性、全元タイプの厳密な normality、元状態のprior p/W、指定output状態prior varpi/W、全補助原子の正確なprior合計、BNE存在、全BNEにおける全nodeの正確な回路評価、全出力typeのunused行動の確率零を同時に保証する。raw補助総量はτ未満。ゲームの利得式や BNE 存在・normality・評価式を入力の仮定やstructure fieldに置いていない。

`Specification` の field は有限係数データだけである。`wire n j` は j<n の場合だけ係数を取り、それ以外は定義で0になる。実再帰関数 `Specification.eval` は

    eval(n) = clip01(Σ_t Σ_b input(n,t,b) x(t,b) + bias(n)
                     + Σ_{j<n} coefficient(n,j) eval(j))

で、node番号の整礎再帰として定義・termination検証済み。`every_bne_evaluates` は actual全BNEの出力確率がこの関数と一致することを証明する。単に方程式を仮定したネットワークに関する命題で止めていない。

## 原子配置と完全な利得計算

元状態は S×T。追加原子は (n,t) のdirect read、(n,j) の全controller/output組、1個の指定output原子。types は false側 S⊕Fin M、true側 T⊕Fin M。観測写像のinjectivityを全ケースで証明済みであり、異なる原子が同じtype profileを与える曖昧さはない。

全組(n,j)を置き、対角をinternal、非対角をreadとする。未来j≥nの係数は0。元host typeの複数行動座標は、同じ(n,t)原子の利得 `input n t (a true)/r` に集約する。その期待値は全行動座標の線形和となる。

各controllerのhigh numerator は `(affineInput-z_n)/W`、lowは0、unusedは `-(card T+M)r/W`。各outputのhigh numerator は `(y_n-1/2)/W`、lowは0、unusedは `-r/W`。読まれる側のoutputは非対角原子と指定output原子で全行動利得0。これらは actualゲームの全状態にわたる期待利得分子を原子へ引き戻し、有限総和をすべて評価して導いた。

係数0の未来read原子も省かず数えて、補助原子数は `a=M*card T+M*M`、共通正規化は `W=1+a*r+varpi`。`r=τ/(2(a+1))` を選べば a*r<τ。有限ゲーム内の利得有界性は FiniteStateBuilder により実証される。r→0で有界定数が発散し得ることは原稿行1343の許容範囲である。

## 原稿との関係の分類

- **通常の省略を形式化**: 全gateを同時配置した場合の完全な高低利得式、passive状態が分子に寄与しないこと、全nodeの順序帰納、unused行動の厳密な劣位。
- **別の有限列挙**: 原稿行1357のreadごとの原子に代えて、同一元typeへの係数を集約し、全node組を用いる。余分な係数0の原子もmassに計上し任意小化している。原稿の主張を弱める変更ではない。
- **別の定数実装**: 定数項は原稿行1357のcommitted helperを追加する代わりに、既存internal原子のhigh利得へ加える。対角high利得 `(bias-indicatorHigh)/r` の期待値により同じ式を正確に得る。余分なcommittedタイプは不要。
- **誤り**: この担当範囲で新たな原稿誤りは発見していない。
- **未解決・対象外**: own-player input用probe、任意Exprからこの係数表へのコンパイル、複数actuator/probe/outputの同時合成、quantile出力段階、一般n人への拡張、actual `ActuatorStatement` 全体。この有限networkの完成を actuator 全補題の完成とは扱わない。
- **ライブラリ障害**: この完成範囲に残る障害はない。

## ファイルと検証

- `KM/GateNetwork.lean`: 係数表、原子、観測、prior、利得、actual有限game、normality、BNE存在。
- `KM/GateNetworkIncentives.lean`: read/internal/passive全期待値とactual分子の有限総和。
- `KM/GateNetworkEquilibrium.lean`: 完全な分子式と全BNEのclipped gate式。
- `KM/GateNetworkEvaluation.lean`: actual再帰評価、[0,1]境界、gate方程式の一意解。
- `KM/GateNetworkRealization.lean`: actual BNE評価、binary supportとlow確率、正確なprior会計、任意小massを含む最終存在定理。

Lean 4.24.0 / Mathlib v4.24.0 の実行で全5ファイルを順にコンパイル成功。最終 `exists_small_network`、`every_bne_evaluates`、`every_bne_output_low` の再帰 `#print axioms` は `[propext, Classical.choice, Quot.sound]` のみ。sorry/admit/未証明axiomなし。既存GateExtension・原稿・参照ファイルは変更していない。
