# 実際の有限elaborationとしての一座標ゲート

`KM/GateExtension.lean` は、原稿 `lem:actuator` Step 1（1349–1367行）の特殊形を、状態・タイプ・共通事前・利得を備える実際の有限elaborationとして構成し、そのすべてのBNEで出力恒等式を証明する。明示的な利得式を入力とする前段の `HelperIncentives` から一歩進み、このファイルではその利得式自体を構成から計算している。

検証した範囲は、既存の二人のプレーヤーをBoolのfalseとtrueで表し、controller所有者をfalse、output所有者をtrueとした**単一の相手のoriginal strategy座標へのaffine式**

\[
\ell(\sigma)=c\,\sigma_1(b\mid t_1)+d
\]

を入力とする一つのゲートである。c,dは任意の実数、有限行動集合A₀,A₁の大きさも任意であり、各集合内に異なるhigh/lowを選ぶ。`exists_designated_actions` は本文の|Aᵢ|≥2からこれらの行動を選べることを証明する。任意の連続関数、複数ゲートの回路、受取人自身のoriginal strategy座標のprobe、複数ラベルによる分布実装、任意人数の完全なactuatorは、この特殊構成の検証範囲に含めない。

元の有限タイプ集合をS,T、任意の共通事前をp∈Δ(S×T)とする。入力条件hS,hTは各行・各列に正確率の状態が少なくとも一つあることであり、`positive_row_iff`, `positive_column_iff` によって各original typeの周辺確率の正値性と同値だと証明している。すべてのoriginal stateに正確率を要求してはいない。

追加タイプはS⊕UnitとT⊕Unitにおけるそれぞれ一つの新要素R,Cである。既存の戦略的プレーヤーは二人のままである。受取人original typeをs₀∈S、読み取るoriginal typeをt₁∈Tとすると、状態は次の有限集合になる。

| 状態 | 観測タイプ | 正規化前の重み | falseの利得 | trueの利得 |
|---|---|---:|---|---|
| original (s,t) | (s,t) | p(s,t) | g₀ | g₁ |
| read | (R,t₁) | r | high: (c·1{a₁=b}+d)/r、low:0、unused:−1 | g₁ |
| internal | (R,C) | r | high: −1{a₁=Chigh}/r、low:0、unused:−1 | high: (1{a₀=Rhigh}−1/2)/r、low:0、unused:−1 |
| output | (s₀,C) | varpi | g₀ | 全行動で0 |

`observe_injective` はこれらの観測タイププロファイルが衝突しないことを証明する。事前は総重みW=1+2r+varpiで割って正規化する。原稿の定数項dを、既存のread状態のhigh利得に直接加算している。原稿のfreshな固定行動タイプを使う定数項の説明とは異なる許容された実装であり、同じaffineインセンティブを与える。原稿の誤りを指摘したものではない。

`game` はこのデータを `FiniteStateBuilder.build` に渡して構成した実際の `Elaboration Bool (Actions A B)` である。各タイプの正の周辺確率、共通事前の総和1、elaboration内部の利得有界性は構成の中で証明される。r→0で利得係数が大きくなることは許され、構成族全体に共通の利得上界は課していない。

`original_normal` は、original typeが現れるすべての正確率状態とすべての行動プロファイルで利得が元のgと一致すると証明する。readのsource、outputのrecipientも含む。`read_source_payoff`, `output_recipient_payoff`, `output_helper_passive` は、これらの指定利得とCのpassive利得0をactual Eの利得表について個別に出力する。

`controller_numerator`, `output_numerator` は、任意のbehavioral strategyでactual Eの全状態を積分し、highの総分子をそれぞれ

\[
\frac{c\sigma_1(b\mid t_1)+d-z_C}{W},\qquad
\frac{y_R-1/2}{W}
\]

と計算する。lowは0、unusedはそれぞれ−2r/W、−r/Wである。r,W>0なのでunusedはlowより厳密に低い。Cがoutputで任意の確率質量を持つことは、正の条件付き分母を変えるだけで、総分子に寄与しない。

`every_bne_output` は、これらの**証明した**総分子式を `HelperIncentives.bne_gate_output_eq_clip` へ渡し、元のgameのすべてのBNEで

\[
z_C=\operatorname{clip}\bigl(c\sigma_1(b\mid t_1)+d,0,1\bigr)
\]

を得る。unusedの劣位や二値support条件、ゲート式を追加の未証明仮定として受け取らない。無差別なhelperの混合もすべて含める。`game_bne_exists` は同じgameのBNE非空性を証明する。

`old_prior`, `output_prior`, `internal_and_read_prior` は、旧状態の確率がp(s,t)/W、指定output状態の確率がvarpi/W、read/internalの総確率が2r/Wであることをactual Eについて証明する。元のpriorは正規化前の総重み1として保存される。

`exists_small_coordinate_gate` は任意のτ>0に対してr=τ/4を選び、readとinternalの正規化前の総質量2r<τを満たす**一つの**有限gameの存在をまとめる。宣言の結論には、全original typeのnormality、旧priorとoutputの質量式、BNE非空性、すべてのBNEでのclip恒等式が含まれる。outputの正規化前の質量varpi>0は外から指定された値をそのまま保持する。タイプ・事前・情報構造は戦略を選ぶ前に固定されている。

`lake build KM.GateExtension` を実際に実行し成功（exit 0）。`exists_small_coordinate_gate`, `every_bne_output`, `game_bne_exists`, 両総分子定理、`original_normal` の再帰的公理依存はすべて `[propext, Classical.choice, Quot.sound]` のみ。記録: `logs/gate-extension-build.log`。

これは原稿の一座標ゲートの実在を閉じた成果であり、一般の `lem:actuator`、実装命題(c)、PDE、主定理を検証完了とするものではない。特にゲート出力は各BNEのoriginal座標に応じた値であり、異なるBNE全体で出力自体が同じ値になるとは述べていない。
