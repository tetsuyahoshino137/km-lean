# 共通 original types を持つ有限構成の同時合成

唯一の数学的基準は読み取り専用 `260908main5.tex`。新規四 module は generic finite component の**実際の Elaboration** を合成する。単一 actuator や PDE の存在をこの module の仮定へ隠して完成扱いするものではない。既に構成された component を受け取る通常の合成補題であり、その component の実体は別 module が供給する。

| 原稿行 | 形式化した箇所 |
|---|---|
| 1338–1345, 1427–1432 | original payoff table の自由な指定、private helper tags、有限性・全型の正周辺・内部 payoff bound、全 BNE に対する保持 |
| 1452–1461 | good types の全状態での exact payoff 指定を可能にする `original_normal`、各 component の同時使用 |
| 1463–1476 | bad types に任意の state/action dependent original table を指定できる合成。具体的な bad table と分子評価は後続担当 |
| 1478–1490 | original raw prior を一度だけ保持し、output raw mass と auxiliary raw mass を加算する正規化 |
| 1535–1545 | 任意有限 player set と dependent finite action sets。出力の相関は component の実状態をそのまま保持 |

## 実定義

`E : K → Elaboration I A` は有限 component family、`original k i : O i → (E k).Types i` は単射。component の型が nested sums/subtypes でもよく、retyping を前提としない。

```
Helper k i = {t : (E k).Types i // t ∉ range (original k i)}
Types i = O i ⊕ (Σ k, Helper k i)
Atom = Σ k, (E k).State
```

`embedType` は original を共通 `O i` に、helper を private `k` tag に送る。各 component 内の embedding は単射。`q : DiscreteProb K`, `∀ k, 0 < q k` に対し atom `(k,t)` の質量を `q k * (E k).prior t` とし、merged full type profile へ実有限 pushforward する。all-original profile の複数 component からの到達は**質量加算**となる。

`game` の original payoff は任意の有限表 `u : I → ActionProfile → mergedState → ℝ`。helper の payoff はその helper 所属 component の full state embedding の逆像で元の payoff を評価し、逆像のない状態ではゼロ。有限の全 payoff table 上の絶対値の総和から内部共通 bound を実証した。正周辺は各 component の正周辺から実際に positive-mass state を選び、正の `q k` と pushforward で導く。`game_bne_exists` は既証明の有限 BNE 存在を適用している。

## 全均衡の同時制限

`restriction σ k` は merged strategy を component の埋め込み上で読む。`restriction_original` により、すべての component は**同じ** original strategy `σ i (.inl o)` を読む。

任意の strategy、component `k`、helper `h`、action `a` について、実際の分子と周辺はそれぞれ

```
mergedNumerator(h,a) = q k * componentNumerator(h,a)
mergedMarginal(h)    = q k * componentMarginal(h)
```

となる。off-component atom は当該 helper tag を持てないため条件付き和からゼロになる。この排除・有限和交換・on-component payoff 同定を証明し、上記等式を前提として受けてはいない。正の係数が相殺され、`helper_interimPayoff` は conditional payoff の**完全な同一性**を与える。

`every_bne_restricts_to_all_components` は、component originals が supported states 上で `IsNormal 0` であることだけを用いて、**任意** merged BNE の restriction が**すべて**の component の BNE であると証明する。component originals はすべての行動が無差別なので、merged original table `u` は arbitrary のままでよい。tie 選択、BNE 一意性、original strategy の外生固定は仮定していない。

`original_normal` は、指定された original table がその型の全 supported states・全 action profiles で `g` に一致するとき actual `IsNormal g` を導く。good/bad を一律に `g` とする制約はない。

## 質量と正規化

`prior_at_helper_atom`: helper を一つでも含む component state の merged mass は `q k * componentMass`。

`prior_at_original_state`: original profile `o` の merged mass は `Σ k, q k * componentPrior(original k o)`。

`outcome_mixture`: 全 full-state action distribution が `Σ k, q k * componentOutcome(restriction σ k)` に一致する。added states を落としていない。`prior_eventMass` も arbitrary event について同じ有限混合恒等式を与える。

raw weights `θ : DiscreteProb K`, `θ k > 0` と component normalizer `W k > 0` に対し、実 normalized weight を

```
Z = Σ k, θ k * W k
q k = θ k * W k / Z
```

と定義し、その確率性・正値性を証明した。component normalized prior を補正なしの `θ k` で混ぜてはいない。

- component original prior が `p(o)/W k` なら、merged original prior は **`p(o)/Z`**。
- component `k` の raw output mass を `varpi k / θ k` として要求すれば、merged output mass は `varpi k / Z`。
- `W k = 1 + aux k + varpi k / θ k` なら、**`Z = 1 + Σ k, θ k * aux k + Σ k, varpi k`**。

これは原稿の original raw mass を一度だけ保つ bookkeeping の明示化であり、数学的主張の変更ではない。原稿では各 block を一つの raw prior に直接 append するが、実装では既に正規化済みの component games を再利用するため、この正規化補正を実証した。

## 実行と範囲

- `KM/FiniteComponentMerge.lean`: 16 定理。
- `KM/FiniteComponentMergeEquilibrium.lean`: 5 定理。
- `KM/FiniteComponentMergeLaws.lean`: 8 定理。
- `KM/FiniteComponentMergeNormalization.lean`: 8 定理。
- 最終 build: `logs/finite-component-merge-normalization-build4.log`, exit 0。
- 全 37 定理および `game`, `prior`, `atomPrior`, `normalizedWeights` の 4 実構成を監査。`scripts/finite_component_merge_audit.lean` / `logs/finite-component-merge-axioms.log`, exit 0。41 宣言すべて `propext`, `Classical.choice`, `Quot.sound` のみ。追加公理・sorry・admit なし。

`q`/`θ` は finite index set 上の確率分布なので empty component family はこの API の対象外。空の block family は original game のみを返す別ケースで扱う必要がある。任意有限人数の合成そのものに二人ゲームや Markov 性の制約はない。

これで generic merge は閉じたが、good/bad の具体的 original payoff table、その actual payoff numerators の極限・error bound、全 realization family への結合は後続作業である。主定理の全構成がこの module だけで完成したという意味ではない。
