# Outcome determinacy with nested groups in Lean 4

This repository formalizes the proof of Theorem 1 in §2, “General finite games,” of *Outcome determinacy with nested groups*. The proof constructs one finite game of incomplete information and controls the distance between the outcomes of **all** of its Bayesian Nash equilibria (BNE).

Start with the [theorem statement](KM/V3/MainTargets.lean), the [assembly of its proof](KM/Nested/Main.lean) and the [proof map](docs/proof-map.md). The public entry point [KM.lean](KM.lean) also imports the earlier Lemma 1 and Corollary 1. To inspect Theorem 1 alone, use `import KM.Nested.Main`.

## Theorem 1

Let $I$ be a finite set of at least two players, let each $A_i$ be a finite set of at least two actions, and write $A=\prod_i A_i$. Player $i$ has payoff $g_i:A\to\mathbb R$. Assume that for every $i$ and every pair of distinct actions $a_i,b_i$, **some** opponents’ action profile $c_{-i}$ satisfies

```math
g_i(a_i,c_{-i})\ne g_i(b_i,c_{-i}).
```

This is the complement of `KM.V3.exceptionalGames`. Individual columns may contain ties. The theorem covers two players, mixed actions and multiple equilibria.

For every $\varepsilon,\rho>0$ there exists a finite elaboration $E$ of $g$ with

```math
\Pr_E(\text{all realized types are normal})\ge 1-\varepsilon,\qquad
\operatorname{BNE}(E)\ne\varnothing,\qquad
\sup_{\sigma,\tau\in\operatorname{BNE}(E)}
 D(\mu_\sigma,\mu_\tau)<\rho.
```

Here $D(p,q)=\tfrac12\sum_{a\in A}|p(a)-q(a)|$. The outcome $\mu_\sigma$ is the ex ante joint action law, with independent randomization conditional on the full type profile.

```lean
import KM.Nested.Main

#check KM.Nested.mainTheoremStatement_proved
-- {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] :
--   KM.V3.MainTheoremStatement (I := I) (A := A)
```

### Model

An [elaboration](KM/Model.lean) keeps the players and actions fixed. It has countable type sets, bounded payoffs and a common prior with a strictly positive marginal for every type. A finite elaboration has finite type sets. A type is normal when its entire payoff table agrees with the base game at **every** positive-probability state containing it. This includes states added in the construction.

Players observe their own types. A strategy assigns a mixed action to each type. In a BNE every action in its support maximizes `KM.Elaboration.interimPayoff`. See [the model](KM/Model.lean) for `KM.Elaboration.IsNormal`, `KM.Elaboration.IsBNE` and `KM.Elaboration.outcomeMass`, [total variation](KM/TotalVariation.lean) for `KM.tv`, and [the outcome criterion](KM/Corollary.lean) for `KM.Elaboration.outcomeDiameter` and `KM.OutcomeDeterminacy`.

### Why nested groups give a uniform bound

1. Draw a hidden length $K$ uniformly from $0,\ldots,N-1$. Players share the first $K$ cards and independently complete their lists. Each list is uniform at every $K$. Conditional on a shared prefix, take the product of the players’ forecasts before averaging over prefixes and lengths.
2. Center a finite grid of cards at a small $b>0$. For sufficiently long lists, most have every coordinate average in $[0,2b]$. For these lists, extra meetings with committed opponents supply the average card while preserving the base payoff table. The other lists receive a payoff adjustment. Normalize the common prior and discard unused types.
3. Derive the list best replies from actual interim payoffs. Compare arbitrary prefixes by pairing next cards that offset changes in the forecasts. On the last card, optimality reduces a difference in play to a count of near ties for unordered action pairs.
4. Work backward over arbitrary groups and then forward along identical prefixes. Average the resulting product-law bound and account for the entire added mass. Choose $b$, then $N$, then $J$ before comparing equilibria. One bound strictly below $\rho$ controls the supremum.

The [proof map](docs/proof-map.md) shows where each estimate enters the argument and links all 57 frozen propositions to their proofs. The scope excludes the calculations in §1, the illustrative $5/8$ calculation in §2 and any strengthening to diameter zero. The result allows different equilibria to induce different outcomes.

## Earlier results carried forward

**Lemma 1.** The exceptional set has Lebesgue measure zero in the finite-dimensional payoff space. This proof requires only a finite player set and nonempty finite action sets.

**Corollary 1.** Under the assumptions of Theorem 1, at most one action distribution is Kajii–Morris robust. The same uniqueness holds when testing only finite elaborations. At most one mixed action profile has a robust product distribution. These statements assert uniqueness only.

A distribution $\mu$ is robust if for every $\delta>0$ there exists $\bar\varepsilon>0$ such that every $\varepsilon$-elaboration with $0<\varepsilon\le\bar\varepsilon$ admits a BNE with $D(\mu_\sigma,\mu)\le\delta$. The full definition allows countably many types. See [definitions and statements](KM/V3/CorollaryTargets.lean).

| Result | Lean proposition | Lean proof |
|---|---|---|
| Theorem 1 | `KM.V3.MainTheoremStatement` | [`KM.Nested.mainTheoremStatement_proved`](KM/Nested/Main.lean) |
| Lemma 1 | `KM.V3.NullStatement` | [`KM.V3.nullStatement_proved`](KM/V3/Null.lean) |
| Corollary 1, finite tests | `KM.V3.FiniteRobustDistributionUniqueStatement` | [`KM.Nested.finiteRobustDistributionUniqueStatement_proved`](KM/Nested/Corollary.lean) |
| Corollary 1, countable types | `KM.V3.RobustDistributionUniqueStatement` | [`KM.Nested.robustDistributionUniqueStatement_proved`](KM/Nested/Corollary.lean) |
| Corollary 1, mixed profiles | `KM.V3.RobustMixedProfileUniqueStatement` | [`KM.Nested.robustMixedProfileUniqueStatement_proved`](KM/Nested/Corollary.lean) |

Theorem 1 stands independently of Lemma 1 and the corollary proofs. The finite-test proof applies Theorem 1 to two candidate distributions in the same elaboration. The countable-type result follows by restriction to finite tests. Taking [marginals](KM/V3/ProductMarginal.lean) recovers each mixed action.

## Reproduce the verification

Use Git, Python 3, Bash and `elan` with `lake` on the executable path. The [toolchain](lean-toolchain) pins Lean **4.24.0**. The [Lake configuration](lakefile.toml) and [manifest](lake-manifest.json) pin Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and record its dependencies. From the repository root run

```sh
lake exe cache get
bash scripts/check-project.sh
```

The [Lake script](scripts/check-project.sh) checks dependency revisions, cleans local build products, rebuilds both libraries and runs the checks. The [GitHub Actions workflow](.github/workflows/lean.yml) uses the same two commands. It runs on pushes, pull requests and manual dispatch.

For a separate [offline verification](scripts/check-offline.sh), provide the pinned external package checkouts and prebuilt dependencies in `.lake/packages` and set `KM_LEAN_BIN` to the Lean 4.24.0 executable. Then run

```sh
bash scripts/check-offline.sh
```

### Reading the checks

- [Source checks](scripts/check_sources.py) compare file inventories and hashes, check imports and scan for forbidden proof shortcuts. [Reused files](checks/reused.sha256) and [frozen targets](KM/Nested/TARGETS.sha256) have separate manifests.
- [Expanded.lean](checks/Expanded.lean) spells out the exceptional set, finiteness, probability, BNE existence and strict supremum bound, and independently states Lemma 1. [CorollaryExpanded.lean](checks/CorollaryExpanded.lean) exposes the robustness quantifiers and the three uniqueness claims.
- [Audit.lean](Audit.lean) checks the named declarations against their propositions and examines proof dependencies. In [route.tsv](checks/route.tsv), 56 rows marked `required` must occur in the main proof’s dependency closure. The `supplement` row checks the deck and list cardinalities separately. The permitted axiom set is `propext`, `Classical.choice` and `Quot.sound`.
- Read `logs/axiom-route-audit.log` for Lake or `logs/Audit.log` for the default offline run. Look for `PROVED` (type check), `OWNER` (declaring module), `EDGE` (direct theorem reference) and `ROUTE` (transitive dependency). The [final check](scripts/check_axioms.py) requires the audit completion marker and inspects the five axiom lists.

Lean checks the formal propositions and their proofs. Judging how the argument corresponds to the prose still requires comparing the statements and their use in the code with the manuscript.

## Sources and history

The full unpublished TeX source containing §2 is identified by SHA-256 `2feb0580137023ac50e721dc748c1b2a259a017dc00af2d660149e9215b58c5b`. Verification requires only the repository and its pinned dependencies.

The main branch contains only the current release, `v3-261214`. Earlier releases remain available under their tags.

- Tag [`v1-260909`](https://github.com/tetsuyahoshino137/km-lean/tree/v1-260909) contains the September 2026 proof with a larger exceptional set and a pure-action corollary. Comments in the inherited model still mention `260908main5.tex` and `KM.KMRobust`. The distributional definition used here is `KM.V3.RobustDistribution`.
- Tag [`v2-261129`](https://github.com/tetsuyahoshino137/km-lean/tree/v2-261129), commit `e540f2989df543cd439a11d51cb2e15632558438`, corresponds to Tetsuya Hoshino’s *Generic Finite Games Have Nearby Incomplete-Information Games with Nearly Unique Equilibrium Outcomes*, version `261127main_c` of 2026-11-27, SHA-256 `50470c1cf3b31f09426e8a154203283658bc9067e8bbab280e8e756c3fc0aa0e`.
- The 17 Lean files carried over unchanged from that tag include the model, theorem statements, Lemma 1, finite BNE existence, product bounds and marginalization. Four of them lie in [KM/V3](KM/V3). That name is the namespace used in release `v2-261129` and does not refer to the present release. [KM/Nested](KM/Nested) supplies the new construction and proof.
- An unpublished intermediate formalization of December 2026 also used these files. The corollary file is taken from it, with the import, namespace and reference to Theorem 1 updated. The [proof map](docs/proof-map.md#source-notes) describes adaptations of general finite-sum and grid arguments.

AI models assisted with writing and checking the Lean code.

## Licenses

The [project MIT license](LICENSE) carries copyright © 2026 Tetsuya Hoshino.

[FixedPointTheorems](FixedPointTheorems) carries its own [MIT license](FixedPointTheorems/LICENSE), copyright © 2026 harfe. This copy derives from [upstream commit `770940ddf9878cf61952ed53d910b92bca841838`](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838), adapted from Lean 4.32.0 to Lean 4.24.0 and retained unchanged from `v2-261129`.
