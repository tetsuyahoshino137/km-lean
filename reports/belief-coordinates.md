# 実際の joint belief と有限行列座標の接続

`KM/BeliefCoordinates.lean`、namespace `KM.BeliefCoordinates`。
唯一の数学的基準は読み取り専用 `260908main5.tex`。
対応箇所は 894–920 行の全相手行動の条件付き分布と `G_i q_i`、
1440–1459 行の good type における補正写像の連続入力である。

**実証した内容:** 固定した actual prior の下で
`TimeAgentPayoff.opponentBelief hN x i t` は、戦略 `x` に関して全 joint-coordinate が連続。
分母は戦略に依存しない型周辺、分子は各相手の behavioral probability の積の有限和であり、
この実際の定義から直接証明した。相手の各 marginal belief への置換はしていない。

- `reindex e p = p ∘ e.symm` は確率性の同値、全質量、支持集合、正座標、
  TV、sup norm、`supportMax` を保存し、連続。
- `beliefVector` は `OpponentProfile A i` を `Fin (card (OpponentProfile A i))` に、
  `actionVector` は own actions を `Fin (card (A i))` に再添字する。
  列は相手の**全同時行動**であり、任意の相関を保持する。
- `beliefPoint` は実際に `Geometry.simplex` の値を持つ連続写像。
  `opponentVector` は逆の再添字で、補正出力を元の joint opponent profile へ戻す。
  その確率性・連続性、元 belief のゼロ座標を保存する性質を証明した。
- `gameMatrix_mulVec_reindex` は任意の joint vector に対する有限和の添字交換。
  その actual 特殊化 `gameMatrix_mulVec_beliefVector` は関数等式

  ```text
  Matrix.mulVec (gameMatrix g i) (beliefVector hN x i t)
    = actionVector i (baseEvaluation hN g x i t)
  ```

  を証明する。`interimPayoff_beliefVector` は幾何側の同義 API にも接続する。
- `errorVector` は actual `feedback − baseEvaluation` の行再添字。
  `errorVector_continuous` と `interimPayoff_add_errorVector` は、それぞれ連続性と
  `Gq + e = actionVector(actual feedback)` を証明する。
  `actionVector_maximizers` は最大化子集合の正確な再添字等式なので全 ties を保持する。
- `errorVector_good_bound` は既に証明済みの actual payoff/noise estimate を使い、
  good type では全戦略・全行について `|e_a(x)| ≤ s + 2η` を導く。
  この bound を前提に置いているのではない。
  `goodCorrectionInput` は実際に
  `Strategy → Geometry.simplex k × Geometry.errorBall m (s + 2η)`
  を定義し、`goodCorrectionInput_continuous` がその連続性を証明する。

good-type 補題の明示入力は `N > 0`、`V` の global Lipschitz 性と
block simplexes 上の actual payoff polynomial との一致、`ν,η ≥ 0`、`s > 0`、
型が戦略非依存 good set に属すること。
これらは `TimeAgentPayoff.exists_fixed_extension_all_finite_problems` の構成と整合する。
有限和の再添字には追加の経済・解析仮定はない。

このファイルは幾何補正写像の**入力と座標変換**を閉じる補助結果であり、
補正写像そのものの構成、actuator、追加型・追加状態の common-prior 実装、
全 BNE の realization や PDE 比較を証明したものではない。

検証: `lake build KM.BeliefCoordinates` 成功。
`scripts/belief_coordinates_audit.lean` で全 30 定理の再帰的公理依存を確認し、
すべて `[propext, Classical.choice, Quot.sound]` のみ。`sorryAx`・追加公理なし。
ログ: `logs/belief-coordinates-build.log`、`logs/belief-coordinates-axioms.log`。
