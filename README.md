# Nearly unique equilibrium outcomes in Lean 4

This repository contains Lean 4 proofs of Theorem 1 and Corollary 1 of the paper

> Tetsuya Hoshino, *Generic Finite Games Have Nearby Incomplete-Information Games with Nearly Unique Equilibrium Outcomes*.

Both parts of each result are proved. The Lean proofs follow the proofs in the paper: Section 4.1 for Theorem 1(a) and Appendix A for Theorem 1(b).

## Results

There are finitely many players, at least two, and each player has finitely many actions, at least two. Fix any $\varepsilon,\rho>0$.

**Theorem 1.**

- **(a)** For every $\eta>0$, every game has an $(\varepsilon,\eta)$-elaboration $E$ with a finite type space such that

```math
\mathrm{BNE}(E)\neq\varnothing
\qquad\text{and}\qquad
\sup_{\sigma,\tilde\sigma\in\mathrm{BNE}(E)}\|\mu_{\sigma}-\mu_{\tilde\sigma}\|_{\mathrm{TV}}<\rho.
```

- **(b)** Every generic game has an $\varepsilon$-elaboration $E$ with a finite type space and the same property.

**Corollary 1.**

- **(a)** Every game has at most one strictly robust action distribution.
- **(b)** Every generic game has at most one Kajii–Morris robust action distribution.

Both parts of the corollary remain true if robustness is required only against elaborations with finite type spaces.

The terms have the following meaning.

- An **elaboration** of a game $g$ has the same players and actions, a countable set of types for each player, a common prior under which every type of every player has positive marginal probability, and bounded payoffs $`u_i(a,t)`$ that may depend on the type profile $t$. Its type space is **finite** if each player has finitely many types.
- A type of player $i$ is **$\eta$-normal** if, conditional on the type, the expected value of $`\max_a|u_i(a,t)-g_i(a)|`$ is at most $\eta$. In an **$(\varepsilon,\eta)$-elaboration**, all players' types are $\eta$-normal with probability at least $1-\varepsilon$. An **$\varepsilon$-elaboration** is the case $\eta=0$.
- $\mathrm{BNE}(E)$ is the set of Bayesian Nash equilibria (BNEs) of $E$. The **outcome** $`\mu_\sigma`$ of a strategy profile $\sigma$ is the ex ante distribution over action profiles that it induces. The total variation distance is denoted by $`\|\cdot\|_{\mathrm{TV}}`$.
- A game is **generic** if no player has two actions that give her the same payoff against every action profile of the opponents.
- An action distribution $\mu$ is **Kajii–Morris robust** if, for every $\delta>0$, there exists $\varepsilon>0$ such that every $\varepsilon$-elaboration has a BNE whose outcome is at total variation distance at most $\delta$ from $\mu$. It is **strictly robust** if, for every $\delta>0$, there exist $\varepsilon,\eta>0$ such that every $(\varepsilon,\eta)$-elaboration has such a BNE.

## Statements and proofs

| Paper | Statement in Lean | Proof in Lean |
|---|---|---|
| Theorem 1(a) | [`KM.PartA.MainTheoremAStatement`](KM/PartA/MainTargets.lean) | [`KM.PartA.mainTheoremAStatement_proved`](KM/PartA/Completion.lean) |
| Theorem 1(b) | [`KM.V3.MainTheoremStatement`](KM/V3/MainTargets.lean) | [`KM.PartB.mainTheoremStatement_proved`](KM/PartB/Final.lean) |
| Corollary 1(a) | [`KM.PartA.StrictlyRobustUniqueStatement`](KM/PartA/MainTargets.lean) | [`KM.PartA.strictlyRobustUniqueStatement_proved`](KM/PartA/Uniqueness.lean) |
| Corollary 1(b) | [`KM.V3.RobustDistributionUniqueStatement`](KM/V3/CorollaryTargets.lean) | [`KM.PartB.robustDistributionUniqueStatement_proved`](KM/PartB/Final.lean) |
| A generic game has at most one robust equilibrium, pure or mixed (Introduction) | [`KM.V3.RobustMixedProfileUniqueStatement`](KM/V3/CorollaryTargets.lean) | [`KM.PartB.robustMixedProfileUniqueStatement_proved`](KM/PartB/MixedProfile.lean) |
| The games that are not generic form a Lebesgue null set (Section 3) | [`KM.V3.NullStatement`](KM/V3/MainTargets.lean) | [`KM.V3.nullStatement_proved`](KM/V3/Null.lean) |
| Corollary 1(a), only elaborations with finite type spaces | [`KM.PartA.FiniteStrictlyRobustUniqueStatement`](KM/PartA/MainTargets.lean) | [`KM.PartA.finiteStrictlyRobustUniqueStatement_proved`](KM/PartA/Uniqueness.lean) |
| Corollary 1(b), only elaborations with finite type spaces | [`KM.V3.FiniteRobustDistributionUniqueStatement`](KM/V3/CorollaryTargets.lean) | [`KM.PartB.finiteRobustDistributionUniqueStatement_proved`](KM/PartB/Final.lean) |
| The result on robust equilibria, only elaborations with finite type spaces | [`KM.PartB.FiniteRobustMixedProfileUniqueStatement`](KM/PartB/MixedProfileTargets.lean) | [`KM.PartB.finiteRobustMixedProfileUniqueStatement_proved`](KM/PartB/MixedProfile.lean) |

In Lean, `IsFinite` is the condition that an elaboration has a finite type space. The two statements of Theorem 1 and the statements whose names begin with `Finite` contain this condition.

The proofs use only the standard axioms of Lean, `propext`, `Classical.choice` and `Quot.sound`.

Lean checks that the statements are proved. Whether the statements say the same as the paper has to be judged by reading them. For this purpose, two files state the results once more with definitions that follow the wording of the paper.

- [ExpandedA.lean](checks/ExpandedA.lean) states Theorem 1(a) as [`main_a`](checks/ExpandedA.lean#L113) and Corollary 1(a) as [`corollary_a_countable`](checks/ExpandedA.lean#L147).
- [ExpandedB.lean](checks/ExpandedB.lean) states Theorem 1(b) as [`main_b`](checks/ExpandedB.lean#L26) and Corollary 1(b) as [`corollary_b_countable`](checks/ExpandedB.lean#L60). It states the next two results in the table as [`mixed_profile_b_countable`](checks/ExpandedB.lean#L78) and [`not_generic_null`](checks/ExpandedB.lean#L87).
- The versions with finite type spaces are [`corollary_a_finite`](checks/ExpandedA.lean#L139), [`corollary_b_finite`](checks/ExpandedB.lean#L52) and [`mixed_profile_b_finite`](checks/ExpandedB.lean#L69).

The theorems [`main_a_pairs`](checks/ExpandedA.lean#L128) and [`main_b_pairs`](checks/ExpandedB.lean#L41) state Theorem 1 with a single bound for all pairs of BNEs in place of the supremum. The definitions are in ExpandedA.lean and [ReaderForm.lean](KM/PartB/ReaderForm.lean), which also prove that they agree with the definitions used in the table. They build on four definitions in [Model.lean](KM/Model.lean), `ActionProfile`, `BaseGame`, `DiscreteProb` and `Elaboration`, and on the definitions that these four use. A reader who compares the results with the paper needs only the definitions and the statements in these four files.

The definitions in Model.lean follow Section 2 of the paper, with three differences in form.

- The players and the actions are the elements of arbitrary finite types. The paper numbers them.
- The set of types of each player is countable. The paper says that the set of type profiles is countable, which is the same because there are finitely many players and the set of type profiles is not empty.
- One constant bounds the payoffs of all players in an elaboration. The paper says that each player's payoff function is bounded, which is the same because there are finitely many players.

## What is not formalized

The formalization covers the results in the table above and the steps in the [proof map](docs/proof-map.md). The other parts of the paper are not formalized. Among them are the following.

- Section 4.1.1, which explains the idea of the proof of Theorem 1(a).
- The statement in Section 4.1 that Theorem 1 does not hold for elaborations with independent types.
- Section 5, the application to potential games.
- Remarks 1 to 4 in Section 3, and the statement that a strictly robust action distribution is Kajii–Morris robust.
- The statements in Section 3 that the set of generic games is dense and that its complement is closed. The formalization proves that the complement is a null set.
- The existence of a BNE in elaborations with infinite type spaces. The results above do not need it. With a finite type space, existence is proved.

The paper notes that Theorem 1(b) implies Theorem 1(a) by a short argument. The formalization does not use this argument. It proves part (a) directly, as Section 4.1 does.

## Organization

| Path | Contents |
|---|---|
| [`KM/PartA/`](KM/PartA) | Theorem 1(a) and Corollary 1(a), following Section 4.1 |
| [`KM/PartB/`](KM/PartB) | Theorem 1(b) and Corollary 1(b), following Appendix A |
| [`KM/V3/`](KM/V3) | The statements of Theorem 1(b) and Corollary 1(b), and the null set |
| [`KM/`](KM) | The model, total variation, and the existence of a BNE in elaborations with finite type spaces |
| [`FixedPointTheorems/`](FixedPointTheorems) | Brouwer's fixed-point theorem |
| [`docs/proof-map.md`](docs/proof-map.md) | Every lemma and main step of the two proofs, with its Lean statement and its Lean proof |
| [`checks/`](checks), [`scripts/`](scripts) | The verification described below |

Files whose names end in `Targets.lean` contain definitions and statements. Their proofs are in the other files. The files directly in `KM/` and those in `KM/V3/` are taken from release `v2-261129` without changes, and their comments refer to earlier versions of the paper. The name of the folder `V3` is unrelated to release `v3-261214`.

## Reproducing the verification

You need Git, `curl`, `tar`, Bash, Python 3.9 or later, and [`elan`](https://github.com/leanprover/elan). The repository fixes Lean 4.24.0 and the version of Mathlib. From the root of the repository, run

```sh
lake exe cache get
bash scripts/check-project.sh
```

The first command downloads Mathlib and its compiled files. The script rebuilds the project from an empty state and writes the output of each step to a new folder in `logs/`. The [GitHub workflow](.github/workflows/lean.yml) runs the same commands after every push. The script succeeds only if the following hold.

- The declarations of the project depend on no axiom apart from the three above. Lean reports these axioms, and an unfinished proof would add the axiom `sorryAx`. The script also searches the Lean files. Apart from comments and strings, they contain no `sorry`, no `axiom` and none of the other words in a fixed list, such as `native_decide` and `implemented_by`. Only the audit program [Audit.lean](checks/Audit.lean) contains three words of this list, which it needs.
- In each row of the table above and of the proof map, the theorem has exactly the type of the statement next to it.
- The proof of Theorem 1(a) uses the theorems of all steps that the proof map lists for it. The same holds for the proof of Theorem 1(b), apart from four statements that are marked there. Neither theorem is used in the proof of the other.
- Lean accepts ExpandedA.lean and ExpandedB.lean, and these files contain the theorems named above.

## Versions

| Release | Contents |
|---|---|
| `v4-261231` (this version) | New proofs of Theorem 1(a) and Theorem 1(b), and of both parts of Corollary 1. |
| [`v3-261214`](https://github.com/tetsuyahoshino137/km-lean/tree/v3-261214) | Theorem 1(b) and Corollary 1(b), with a proof based on nested groups. |
| [`v2-261129`](https://github.com/tetsuyahoshino137/km-lean/tree/v2-261129) | Theorem 1(b) and Corollary 1(b), with the proof in the paper as of November 2026. |
| [`v1-260909`](https://github.com/tetsuyahoshino137/km-lean/tree/v1-260909) | The first version, with a larger exceptional set of games and with robustness defined for pure action profiles. |

The paper is available on [Zenodo](https://doi.org/10.5281/zenodo.25869301). This version of the repository corresponds to the TeX file of December 31, 2026, with SHA-256 `62544fa6b62f0b1cdd7603b1bff77046efdcf4e4967f36425447d6b006fe26a0`. The version on Zenodo, dated January 1, 2027, differs from this file in the exposition. The definitions, the statements of Theorem 1 and Corollary 1, and the steps of their proofs are mathematically the same.

The files that state Theorem 1(b) and Corollary 1(b) are identical in `v2-261129`, `v3-261214` and this version. Releases from `v3-261214` on are archived on [Zenodo](https://doi.org/10.5281/zenodo.25182346).

## Use of AI

The Lean code in `KM/` was written and checked with AI models.

## Citation and licenses

To cite this repository, use the entry in [CITATION.cff](CITATION.cff), which GitHub shows under "Cite this repository".

The project is available under the [MIT license](LICENSE), copyright © 2026 Tetsuya Hoshino. The folder [FixedPointTheorems](FixedPointTheorems) has its own [MIT license](FixedPointTheorems/LICENSE), copyright © 2026 harfe. It is adapted from [commit `770940d`](https://github.com/harfe/fixed-point-theorems-lean4/tree/770940ddf9878cf61952ed53d910b92bca841838) of the original repository to Lean 4.24.0.
