# KM robustness in Lean 4

## What is proved

Consider a finite game with at least two players and at least two actions per player in which no player has two identical payoff rows. For any $\varepsilon,\rho>0$, Theorem 1 gives a finite elaboration with a Bayesian Nash equilibrium, prior probability at most $\varepsilon$ that at least one player's type is nonnormal, and equilibrium outcome diameter strictly below $\rho$ in total variation. Lemma 1 proves that the exceptional set of games with identical payoff rows for some player is Lebesgue null. Corollary 1 gives at most one Kajii–Morris robust action distribution and at most one robust mixed action profile, with distribution uniqueness also proved when robustness is tested only on finite elaborations.

Fix a finite player set $I$, finite action sets $A_i$, the action profiles $A=\prod_{i\in I}A_i$, and the payoff space $\mathcal G=\prod_{i\in I}\mathbb R^A$. Write $\Delta(S)$ for the probability distributions on $S$. A game $g=(g_i)_{i\in I}$ is exceptional when two different actions of the same player give that player the same payoff for every action profile of the opponents. In symbols,

```math
\mathcal Z=\left\{g\in\mathcal G:
  \exists i\in I,\ \exists b,c\in A_i,\ b\ne c,\quad
  \forall a_{-i}\in\prod_{j\ne i}A_j,\quad
  g_i(b,a_{-i})=g_i(c,a_{-i})\right\}.
```

**Theorem 1.** Suppose $|I|\ge 2$ and $|A_i|\ge 2$ for every $i$. For every $g\in\mathcal G\setminus\mathcal Z$, every $\varepsilon>0$, and every $\rho>0$, there is a finite $\varepsilon$-elaboration $E$ of $g$ with

```math
\operatorname{BNE}(E)\ne\varnothing,\qquad
\sup_{\sigma,\tilde\sigma\in\operatorname{BNE}(E)}
  \|\mu_\sigma-\mu_{\tilde\sigma}\|_{\mathrm{TV}}<\rho.
```

**Lemma 1.** In the finite-dimensional payoff space, $\operatorname{vol}_{\mathcal G}(\mathcal Z)=0$, where $\operatorname{vol}_{\mathcal G}$ is Lebesgue measure. The Lean lemma holds for any finite $I$ and any family of nonempty finite $A_i$.

**Robustness.** For a fixed $g$, an action distribution $\mu\in\Delta(A)$ is *Kajii–Morris robust* if for every $\delta>0$ one can choose $\bar\varepsilon>0$ such that, for every $0<\varepsilon\le\bar\varepsilon$ and every $\varepsilon$-elaboration $E$ of $g$,

```math
\exists \sigma\in\operatorname{BNE}(E),\qquad
\|\mu_\sigma-\mu\|_{\mathrm{TV}}\le\delta.
```

Here $E$ may have countably many types. Write $R_g(\mu)$ for this predicate and $R_g^{\mathrm{fin}}(\mu)$ for the same predicate with the quantifier over $E$ restricted to finite elaborations. A mixed action profile $x=(x_i)_{i\in I}$, with $x_i\in\Delta(A_i)$, is robust if $R_g(\mu_x)$ holds for its product distribution $\mu_x(a)=\prod_i x_i(a_i)$.

**Corollary 1.** Suppose the player and action sizes satisfy the assumptions of Theorem 1. Fix $g\in\mathcal G\setminus\mathcal Z$.

1. For $\mu,\mu'\in\Delta(A)$, $R_g(\mu)\land R_g(\mu')\implies\mu=\mu'$.
2. For mixed profiles $x,x'$, $R_g(\mu_x)\land R_g(\mu_{x'})\implies x_i(a_i)=x'_i(a_i)$ for every $i$ and $a_i$.
3. The footnote gives the stronger distribution statement $R_g^{\mathrm{fin}}(\mu)\land R_g^{\mathrm{fin}}(\mu')\implies\mu=\mu'$.

The following names are in the `KM.V3` namespace. The statement files are [MainTargets.lean](KM/V3/MainTargets.lean) and [CorollaryTargets.lean](KM/V3/CorollaryTargets.lean).

| Manuscript label | Lean statement or definition | Lean proof |
|---|---|---|
| §3.1, $\mathcal Z$ | `exceptionalGames` | Definition |
| Theorem 1, `thm:outcome_determinacy` | `MainTheoremStatement` | [`mainTheoremStatement_proved`](KM/V3/Main.lean) |
| Lemma 1, `lem:null_zero_set` | `NullStatement` | [`nullStatement_proved`](KM/V3/Null.lean) |
| `def:robust` and finite restriction | `RobustDistribution`, `RobustMixedProfile`, `FiniteRobustDistribution` | Definitions |
| Corollary 1, `cor:main`, distributions | `RobustDistributionUniqueStatement` | [`robustDistributionUniqueStatement_proved`](KM/V3/Corollary.lean) |
| `cor:main`, mixed profiles | `RobustMixedProfileUniqueStatement` | [`robustMixedProfileUniqueStatement_proved`](KM/V3/Corollary.lean) |
| `cor:main`, footnote | `FiniteRobustDistributionUniqueStatement` | [`finiteRobustDistributionUniqueStatement_proved`](KM/V3/Corollary.lean) |

## Model and outcomes

An elaboration $E=(u,T,P)$ has the same players and actions as $g$. Each $T_i$ is countable, $T=\prod_i T_i$, $P\in\Delta(T)$ is a common prior, and the payoffs $u_i:A\times T\to\mathbb R$ are bounded. For every type $s\in T_i$ its marginal is $P_i(s)=\sum_{t_{-i}}P(s,t_{-i})>0$. The elaboration is finite if every $T_i$ is finite.

A type $s\in T_i$ is *normal* for $g$ if, for every $a\in A$ and every $t_{-i}$ with $P(s,t_{-i})>0$, one has $u_i(a,(s,t_{-i}))=g_i(a)$. The condition for an $\varepsilon$-elaboration is

```math
\varepsilon\ge 0,\qquad
P\bigl(\{t\in T:\ t_i\text{ is normal for }g\text{ for every }i\}\bigr)\ge 1-\varepsilon.
```

A strategy assigns each type $s$ a mixed action $\sigma_i(\cdot\mid s)\in\Delta(A_i)$. With $t=(s,t_{-i})$, the interim payoff from playing $b\in A_i$ is

```math
U_i(b\mid s;\sigma)=
\sum_{t_{-i}}\frac{P(s,t_{-i})}{P_i(s)}
\sum_{a_{-i}}\left(\prod_{j\ne i}\sigma_j(a_j\mid t_j)\right)
u_i((b,a_{-i}),t).
```

The profile $\sigma$ is a Bayesian Nash equilibrium (BNE) if $\sigma_i(b\mid s)>0$ implies $U_i(b\mid s;\sigma)\ge U_i(c\mid s;\sigma)$ for every $i,s,b,c$. Its ex ante action distribution $\mu_\sigma$ is the BNE outcome. The formulas for an outcome and the distance between two outcomes are

```math
\mu_\sigma(a)=\sum_{t\in T}P(t)\prod_i\sigma_i(a_i\mid t_i),
\qquad
\|\mu-\mu'\|_{\mathrm{TV}}=\tfrac12\sum_{a\in A}|\mu(a)-\mu'(a)|.
```

The declarations for `def:elaboration`, `def:normal` and `eq:exact_normality` are `KM.Elaboration` and its `IsFinite`, `IsNormal` and `IsEpsilonElaboration`. The same namespace contains `Strategy`, `interimPayoff`, `IsBNE`, `outcomeMass` and `outcomeDiameter`. Total variation is `KM.tv`. [Model](KM/Model.lean) · [Total variation](KM/TotalVariation.lean) · [Diameter and outcome determinacy](KM/Corollary.lean)

## Correspondence and scope

Lean's kernel checks proofs of the stated propositions. The correspondence between these propositions and the manuscript was checked by reading the definitions, quantifiers and estimates alongside the manuscript.

- Players and actions in Lean are arbitrary finite types. The manuscript numbers them. Theorem 1 retains both lower bounds on cardinality and states BNE existence explicitly, using finite-elaboration BNE existence from the model. Lemma 1 needs only nonempty action sets and imposes no lower bound on the number of players.
- The manuscript specifies countability or finiteness of $T$, and the Lean predicates specify it for each $T_i$. For finitely many players these formulations agree here, since a probability distribution of total mass one ensures the product is nonempty. Lean uses a single payoff bound for all players, obtainable by taking the maximum of finitely many individual bounds.
- `Elaboration` contains $u,T,P$ independently of $g$. The relation to $g$ enters through `IsNormal`. Lean includes $\varepsilon\ge0$ in `IsEpsilonElaboration`, while the manuscript specifies it when introducing the parameter.
- Lean represents outcomes by their point probabilities. The function `tv` accepts real-valued functions on the finite outcome space and applies here to probability mass functions. The expanded theorem check spells out the exceptional set, finite-elaboration condition, existence and strict supremum bound. It retains named model definitions such as `Elaboration`, `IsNormal`, `IsBNE`, `outcomeMass` and `tv`.

The three inherited statement-layer files [Model.lean](KM/Model.lean), [TotalVariation.lean](KM/TotalVariation.lean) and [Corollary.lean](KM/Corollary.lean) are unchanged. Their comments refer to the earlier manuscript `260908main5.tex`, its `thm:main` and the `def:robust` annotation on `KM.KMRobust`. That declaration defines the earlier pure-action notion and is unused by the present results. The current `def:robust` corresponds to `KM.V3.RobustDistribution` in [CorollaryTargets.lean](KM/V3/CorollaryTargets.lean).

The example in §4 (Proposition 1 and Lemmas 2–8), Appendix B and §5 are outside the formalization. The assertion of Proposition 1 is a special case of Theorem 1.

## Appendix A proof route

Theorem 1 uses Lemma A to compare approximate response rules, Lemmas B–E to construct a finite elaboration, and Lemmas F–I to control its equilibrium outcomes and the probability of normal types. The proof first fixes the separating beliefs and constants, then the number $N$ of noise vectors, the comparison tolerance and the allowable response error, and finally the signal grid size $J$. The strict diameter estimate follows from a common upper bound on the distances of all equilibrium pairs. Finite BNE existence supplies an equilibrium. [Assembly of Theorem 1](KM/V3/Main.lean)

The tables give names relative to the namespace in each heading. The freeze manifests identify the statement files used by these proofs.

### A.1. Comparing response rules (`KM.V3.Comparison`)

| Manuscript label or step | Lean statement | Lean proof |
|---|---|---|
| `eq:Z`, terminal partial sum | `TerminalSumStatement` | `terminalSumStatement_proved` |
| `eq:averaging`, Step 1 | `AveragingStatement` | `averagingStatement_proved` |
| $(\mathrm C_k)$, backward induction | `ConditionalControlStatement` | `conditionalControlStatement_proved` |
| $(\mathrm F_k)$, forward induction | `SameHistoryStatement` | `sameHistoryStatement_proved` |
| Lemma A, `lem:comparison` | `ComparisonStatement` | `comparisonStatement_proved` |

`partialSum`, `conditionalValue`, `averageRule`, `responseCondition` and `gamma` give `eq:partial_sum`, `eq:Yk`, `eq:Z`, `eq:response_condition` and `eq:gamma`. Step 1 translates the midpoint grid cyclically in each coordinate and counts points that wrap around. This gives the manuscript's displacement tolerance and averaging coefficient. The tower identity `conditionalValue_tower` follows by counting the extensions of each observed sequence of noise vectors. The proof uses an arbitrary nonnegative bound $M$ on the terminal value, admits $M=0$, and chooses the induction tolerances accordingly. [Statements](KM/V3/ComparisonTargets.lean) · [Averaging estimate](KM/V3/Averaging.lean) · [Comparison proof](KM/V3/Comparison.lean)

### A.2. Response and threshold distributions (`KM.V3.Geometry`)

| Manuscript label or step | Lean statement | Lean proof |
|---|---|---|
| `eq:constants` | `ChooseConstantsStatement` (uses `ConstantsStatement`) | `chooseConstantsStatement_proved` |
| Beliefs $q_i^0$ separating own actions | `FixedBeliefStatement` | `fixedBeliefStatement_proved` |
| `eq:gap_set`, measure of the near-tie set | `GapStatement` | `gapStatement_proved` |
| Lemma B, `lem:response`, `eq:f_discrete` | `ResponseStatement` | `responseStatement_proved` |
| Lemma C, `lem:threshold` | `ThresholdStatement` | `thresholdStatement_proved` |
| `eq:N`, choice of $N$ | `ChooseNStatement` | `chooseNStatement_proved` |
| Lemma D, `lem:small_noise`, `eq:bias` | `SmallNoiseStatement` | `smallNoiseStatement_proved` |

The proof obtains $q_i^0$ by choosing positive weights outside finitely many payoff-tie subspaces and normalizing. Lemma B estimates ambiguous responses on disjoint half-open cells. Lemma C bounds total variation by applying the threshold estimate to the event of actions with nonnegative probability difference. Lemma D cancels cross terms by reflecting grid coordinates and constructs the small-noise law from successive cumulative differences. [Statements](KM/V3/GeometryTargets.lean) · [Separating beliefs](KM/V3/FixedBelief.lean) · [Thresholds](KM/V3/Threshold.lean)

### A.2. The finite elaboration (`KM.V3.Prior.Data`)

| Manuscript label or step | Lean statement | Lean proof |
|---|---|---|
| `eq:pi_signal`, private signals | `SignalFormulaStatement` | `signalFormulaStatement_proved` |
| `eq:total_mass`, four component masses | `TotalMassStatement` | `totalMassStatement_proved` |
| Validity and finiteness of $E_J$ | `ConstructionStatement` | `constructionStatement_proved` |
| `eq:numerator`, interim payoff | `NumeratorBridgeStatement` | `numeratorBridgeStatement_proved` |
| `eq:rule`, range of the induced rule | `RuleRangeStatement` | `ruleRangeStatement_proved` |
| `eq:terminal_sum`, `eq:average_action` | `RuleIdentitiesStatement` | `ruleIdentitiesStatement_proved` |
| Lemma E, `lem:mixture`, `eq:mixture` | `MixtureStatement` | `mixtureStatement_proved` |
| `eq:chi_identity` | `ChiIdentityStatement` | `chiIdentityStatement_proved` |

`pi1` through `pi4` are the small-noise, large-noise, comparison and private-signal components of the prior. Their sum is normalized in `priorMass`. The formal proof witnesses positive type marginals using the private-signal component for original types, the comparison component for threshold types, and a small-noise all-commitment profile for commitment types. The construction applies to every finite player set with at least two players, including the two-player case, and to the case in which the large-noise set is empty. [Definitions](KM/V3/PriorTargets.lean) · [Validity](KM/V3/PriorValidity.lean) · [Lemma E](KM/V3/Mixture.lean)

### A.3–A.4. Equilibrium and completion (`KM.V3.Prior.Data`)

| Manuscript label or step | Lean statement | Lean proof |
|---|---|---|
| Lemma F, `lem:added_types` (i)–(iv) | `AddedTypesStatement` | `addedTypesStatement_proved` |
| `eq:Pi1`, small-noise payoff contribution | `SmallContributionStatement` | `smallContributionStatement_proved` |
| `eq:Pi2`, large-noise payoff contribution | `LargeContributionStatement` | `largeContributionStatement_proved` |
| `eq:Pi2_error` | `LargeErrorStatement` | `largeErrorStatement_proved` |
| `eq:Pi12`, first two components together | `CombinedContributionStatement` | `combinedContributionStatement_proved` |
| Lemma G, comparison-type component | `ComparisonContributionStatement` | `comparisonContributionStatement_proved` |
| Lemma G, private-signal component | `SignalContributionStatement` | `signalContributionStatement_proved` |
| Lemma G, `lem:original_payoffs`, `eq:goal` | `OriginalPayoffsStatement` | `originalPayoffsStatement_proved` |
| Lemma H, `lem:bne_response`, `eq:eJ` | `BNEResponseStatement` | `bneResponseStatement_proved` |
| Lemma I, `lem:normal`, `eq:normal_bound` | `NormalStatement` | `normalStatement_proved` |
| `eq:Z_close`, uniform comparison for large $J$ | `ZCloseStatement` | `zCloseStatement_proved` |
| `eq:outcome_split` | `OutcomeSplitStatement` | `outcomeSplitStatement_proved` |
| `eq:diameter_1` | `DiameterOneStatement` | `diameterOneStatement_proved` |
| `eq:diameter_2` | `DiameterTwoStatement` | `diameterTwoStatement_proved` |

For F(iv), the proof bounds the mass within half a grid cell of a threshold, obtaining $(|A_j|-1)/J$ and hence the stated $2(|A_j|-1)/J$. Lemma G computes the payoff contributions conditional on a full noise sequence before averaging over unobserved noise. The outcome decomposition and the two diameter estimates in A.4 apply to arbitrary strategy profiles under their stated hypotheses. [Statements](KM/V3/ProofTargets.lean) · [Threshold-grid estimate](KM/V3/ThresholdGrid.lean) · [Diameter estimates](KM/V3/Diameter.lean)

The corollary applies Theorem 1 to one finite elaboration at tolerances common to both candidate distributions. The outcome diameter and the triangle inequality give equality of the distributions. A distribution robust against all elaborations is robust against finite ones, so finite-case uniqueness implies the first claim of Corollary 1. Equality of product distributions then gives equality of mixed actions by taking each player's marginal. [Corollary proof](KM/V3/Corollary.lean) · [Product marginal](KM/V3/ProductMarginal.lean)

## Build and checks

Use Git, Python 3, Bash and Lean's toolchain manager `elan`, with `lake` on the executable path. The project pins Lean **4.24.0** and Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. From the repository root, fetch the Mathlib cache and build the project and its fixed-point library.

```sh
lake exe cache get
lake build
lake build FixedPointTheorems
```

Run the full verification from the same directory.

```sh
bash scripts/check-project.sh
```

| Check | What it verifies |
|---|---|
| Toolchain, dependency pins and builds | The installed Lean version and dependency revisions agree with the project records. The project and the bundled fixed-point library compile. |
| Source hashes | Checks the Lean source inventory and SHA-256 hashes, including the reused sources and the frozen main, appendix and corollary statements. The manuscript hash identifies the input version and the checks run without the manuscript. |
| Source scan | Scans Lean code for proof placeholders, added axioms and forbidden compiler or elaborator directives. Checks the single permitted local heartbeat setting. |
| Expanded statements | Rechecks the expanded forms of Theorem 1, Lemma 1 and all three corollary statements, including the finite restriction and equality of marginal probabilities. |
| Finite BNE, comparison and construction | Checks the reused finite BNE theorem and the declarations and proof dependencies used in the comparison and construction. |
| Kernel declarations and axioms | Checks each named proof against its frozen proposition and traverses the dependencies of the V3 theorems. The five final declarations use only `propext`, `Classical.choice` and `Quot.sound`. |
| Proof routes | Checks that Theorem 1 depends on the appendix proofs and finite BNE existence. All three corollary proofs depend on Theorem 1. Their routes also check the diameter and triangle bounds, reduction to the finite case and recovery of marginals. |

The verification writes its logs under `logs/`. The GitHub Actions workflow runs on pushes and pull requests. [Workflow](.github/workflows/lean.yml) · [Verification script](scripts/check-project.sh) · [Declaration and dependency audit](Audit.lean)

## Repository layout

| Path | Contents |
|---|---|
| `KM.lean` | Public import for Theorem 1, Lemma 1 and Corollary 1 |
| `KM/` | Model, total variation, outcome determinacy, and reused results on BNE existence and product distributions |
| `KM/V3/` | Frozen `*Targets.lean` statements, their proofs, and `TARGETS.sha256` and `COROLLARY_TARGETS.sha256` |
| `FixedPointTheorems/` | Brouwer fixed-point theorem and supporting proofs |
| `Audit.lean`, `checks/`, `scripts/` | Declaration audits, expanded statements, hash records and verification scripts |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Lean version, build targets and exact package revisions |
| `.github/workflows/lean.yml` | Continuous integration |

## Manuscript and earlier version

The manuscript is unpublished. This formalization corresponds to Tetsuya Hoshino, *Generic Finite Games Have Nearby Incomplete-Information Games with Nearly Unique Equilibrium Outcomes*, version `261127main_c`, dated 2026-11-27. The SHA-256 of the source is `50470c1cf3b31f09426e8a154203283658bc9067e8bbab280e8e756c3fc0aa0e`. This section will be updated when the manuscript is public.

The September 2026 version, with a different proof, a larger exceptional set and a corollary about pure actions, is available at tag `v1-260909`.

## Provenance

This Lean code was written and checked with assistance from AI models.

## License

The Lean code is distributed under the MIT License, copyright © 2026 Tetsuya Hoshino. [Project license](LICENSE)

The code in `FixedPointTheorems/` is distributed under the MIT License, copyright © 2026 harfe. It comes from commit `770940ddf9878cf61952ed53d910b92bca841838` of harfe's library, adapted from Lean 4.32.0 to Lean 4.24.0. [Upstream source](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) · [Library license](FixedPointTheorems/LICENSE)
