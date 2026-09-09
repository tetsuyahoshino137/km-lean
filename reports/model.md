# モデル・系・独立照合の検証記録

対象は `260908main5.tex` のみ。原稿を変更していない。以下の行番号はこの原稿の行番号である。

## Section 1 と Lean の対応

| 原稿 | Lean 宣言 | 内容・検証範囲 |
|---|---|---|
| 69行 | `BaseGame`, `ActionProfile` | 有限プレーヤーと有限行動集合を固定する。本文の各行動数2以上の条件は最終 generic theorem 側で課す。定義自体は一般化している。 |
| `def:elaboration`, 79–83行 | `Elaboration` | 可算タイプ、共通事前、各タイプの正周辺確率、各 elaboration 内部の有界利得。各 elaboration は同じ `I,A` を引数とするのでhelper導入でプレーヤー集合を変えられない。 |
| `def:normal`, `eq:exact_normality`, 85–95行 | `Elaboration.IsNormal`, `IsEpsilonElaboration` | 該当タイプが現れる全正確率状態と全行動プロファイルで `u=g`。追加状態も除外されない。 |
| 97行 | `Strategy`, `interimPayoff`, `IsBNE` | 各タイプが有限確率ベクトルを選ぶ。interim利得の積は対戦相手のみ。正の周辺確率で割って条件づけ、正確率の自己行動は全代替純粋行動以上の利得を得る。 |
| `eq:action_distribution`, 98–101行 | `outcomeMass`, `outcome`, `outcome_total`, `outcome_nonneg` | 全状態を可算和で平均した全行動分布。非負性と総和1を証明済み。原タイプへの制限はない。 |
| 104行 | `Elaboration.bne_exists_of_paper_actions` | **追補で証明済み**。一般の有限 elaboration におけるactual BNE存在。詳細は `reports/finite-bne.md`。 |
| `def:robust`, 127–131行 | `KMRobust` | 全可算 elaboration に量化。許容誤差を固定して閾値を選び、全小誤差と全 elaboration に対し均衡を選ぶ。 |
| `thm:outcome_determinacy`, 112–118行 | `OutcomeDeterminacy` | 証明すべき命題の定義。`∀ε>0 ∀ρ>0 ∃E` の順序、同一有限Eの全BNE対のTV距離の上限を保つ。BNE非空性も明示的に要求する。 |
| `thm:main`, 133–140行 | `atMostOneRobust_of_outcomeDeterminacy` | **条件付きで証明済み**。唯一の未証明数学的前提は明示引数 `hdet : OutcomeDeterminacy g`。generic gameに対する主定理は未証明。 |

`DiscreteProb` は非負の実数質量、絶対可算和、総和1を持つ確率分布である。`mixture` と `independentAction` は、それぞれ事前分布による混合と各状態での独立混合を確率分布として構成した。事前のnormal事象と全outcomeに使う可算和の収束も証明した。`interimNumerator_summable` は有界利得から各タイプの期待利得の絶対収束を証明しており、Leanの未収束無限和の既定値に依存しない。

`interimPayoff_eq_of_opponents_eq` では、他のプレーヤーの行動戦略が同じなら、当該プレーヤーの戦略を任意に変更してもそのプレーヤーの各タイプの純粋行動評価が同じであることを証明した。通常のBNEと、自己戦略座標にも依存し得るfeedback評価を混同しないための対応確認である。この追加後の `lake build KM.Model` も成功し、`logs/model-build-latest.log` に記録した。

構造体の利得上界はプレーヤー間で共通だが、`internal_payoff_bound_iff` で原稿の「各プレーヤーの利得が有界」と有限プレーヤー集合の下で同値であることを証明した。elaborationの族全体に共通の上界は課していない。

## 系の数学的意味と仮定検査

異なる頑健プロファイル `a,b` を仮定し、原稿通り `δ=1/4` と両頑健閾値の最小値を使う。主定理の**同じE**から `a` と `b` にそれぞれ3/4以上を置くBNEを得る。二点の質量和が1以下であることと、一点の質量差がTV以下であることから、両均衡の距離は1/2以上。一方、上限への弱不等式と上限の厳密上界1/2から矛盾する。

Leanが系の証明を検査済みであることは、`hdet` の証明を意味しない。系の公理依存は `[propext, Classical.choice, Quot.sound]` のみだが、宣言の明示引数に未証明の主定理が残る。そのため系の無条件の完全検証とは報告しない。

139行の `which contradicts Theorem~\ref{thm:main}` は自己参照であり、正しい参照先は `thm:outcome_determinacy` である。これは参照の誤植として記録する。Lean証明の依存は主定理から系への一方向であり、数学的な循環は作っていない。原稿の修正は行っていない。

## Gate と Regularization の独立の意味照合

親担当の `KM/Gate.lean` と `KM/Regularization.lean` を宣言から読み、原稿と照合した。

`BinaryBestResponse(p,d)` は `0≤p≤1` に加えて `p>0⇒d≥0`、`p<1⇒d≤0` を要求する。従ってhigh/lowの両方が正確率なら利得差dは0であり、同順位での任意の混合を許す。`gate_output_eq_clip` は `y` が差 `ℓ−z` へのBR、`z` が差 `y−1/2` へのBRという条件だけから `z=max(0,min(ℓ,1))` を証明する。これは1351–1365行の局所インセンティブ計算と一致し、端点ℓ=0,1も排除していない。ただし有限state・type・priorの構成や非指定行動の排除に未接続であり、`lem:actuator` 全体の証明ではない。

`feedback_support_iff_regularized_max` は、固定した有限ベクトルYとη>0、単体上のxに対して、`supp(x)⊆argmax(Y−2ηx)` と `x` が `y·Y−η‖y‖²` を全単体上で最大化することの同値を証明する。`supportMax_iff_VI` と `VI_iff_regularized_max` が中間の変分不等式を接続する。係数は厳密に2ηであり、Yの戦略依存性は微分していない。必要性は原稿517行の方向微分を使わず、正の小さいtを明示して凸結合への目的関数差が正になるという同じ結果の別証明である。この宣言まででは最大化解の一意性、Euclidean projectionとの同一視、Lipschitz性は未証明であり、519–523行までの全主張を検証済みとしない。

## 実行

2026-09-09、固定環境 Lean 4.24.0 / Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` で `lake build KM.Model KM.TotalVariation KM.Corollary` を実行し成功した。追加の絶対収束・内部上界同値を実装後も `lake build KM.Model KM.Corollary` が成功。ログは `logs/model-corollary-build.log`。

Mathlibソースで `brouwer|kakutani|sperner|nash equilibrium|schauder` および凸集合・ホモトピー・距離空間の固定点APIを検索した。現バージョンでは一般Nashに利用できるBrouwer/Kakutani結果は見つからず、見つかった縮小写像の固定点定理は一般ゲームに適用できない。Spernerのヒットは反鎖の定理であり、単体の彩色補題ではない。検索結果は `reports/fixed_point_search.txt`。これはライブラリ上の未接続箇所であり、原稿104行の数学が誤りであることを示さない。

**後続作業で解決：** 親担当が公開Brouwer証明を固定環境へ移植して実行検証し、Nash写像による連続評価問題の存在を証明した。その結果を `KM/FiniteBNE.lean` でactual finite elaborationへ接続したため、一般の有限BNE存在は現在は検証済みである。上の検索結果は当初の環境調査の記録であって、現在もBNE存在が未証明であるという意味ではない。

## 追補：一人プレーヤーの特殊場合は依存を閉じて検証済み

原稿763行を `KM/OnePlayer.lean` に実装した。`I=Unit`, `A_i=B` の範囲で、任意の有限Bについて `mainTheoremStatement_unit` が原稿の正確な `MainTheoremStatement` を証明する。本文通り|B|≥2を仮定し、非空性もその条件から導く。対応する `corollaryStatement_unit` も証明済み。

証明は実際の `exceptionalGames` の外側という条件から、純粋行動間の利得に同順位がないことを導く。有限集合上の最大値を取り、一意の最大化行動bを得る。一つのタイプ、確率1の一状態、原稿通りの利得表を持つ `oneType g` を構成する。これは0-elaborationであり、明示的な純粋戦略 `pureStrategy g b` がBNEである。任意に取ったBNEはb以外に正確率を置けないため、**すべてのBNEの全状態のoutcome** は同一。距離集合は厳密に `{0}` となり、その上限0は任意のρ>0未満である。

`outcomeDeterminacy_generic`, `atMostOneRobust_generic`, `mainTheoremStatement_unit`, `corollaryStatement_unit` を実行して公理依存を出力し、すべて `[propext, Classical.choice, Quot.sound]` のみであることを確認した。最終二つの宣言には、未証明の数学的仮定、BNE存在仮定、`hdet` 引数は残らない。`lake build KM.OnePlayer` は成功し、`logs/one-player-build.log` に保存した。

これは一人の場合の証明であり、二人以上や任意有限人数の主定理の完全検証とは区別する。また任意の一元集合IからUnitへの輸送定理はまだ書いていない。数学的内容は一人の場合そのものだが、Lean宣言の正確な型の範囲はI=Unitである。

正則化の後続モジュールで最大化点の一意性、存在、Euclidean projectionの特徴づけ、Euclidean Lipschitz評価が追加されたため、それらの最新の独立照合は `reports/semantic-audit.md` を参照する。本書の上記Regularization節は当該モジュール単体の範囲の記録である。
