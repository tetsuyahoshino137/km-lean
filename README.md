# Lean formalization of outcome determinacy and KM robustness

This repository accompanies **Generic Games Have Elaborations with Nearly Unique Equilibrium Outcomes** by Tetsuya Hoshino. It contains the proof sources, reproduction instructions, and verification reports. See the [author's website](https://www.tetsuyahoshino.com/) for the paper listing.

This package contains Lean proofs of the main outcome-determinacy theorem and its KM-robustness corollary in [260908main5.tex](paper/260908main5.tex). The proof covers arbitrary finite player sets, with at least two actions per player, outside the manuscript's explicit exceptional set. The exceptional set's Lebesgue nullity is also proved.

The formalized results and their limits are described in [verified scope](reports/verified-scope.md). The [publication validation record](reports/publication-validation.md) documents checks performed on this distribution; the original formalization's [verification record](reports/verification.md) is a separate historical record.

The reference manuscript has SHA-256:

```text
602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806
```

[PaperStyle.sty](paper/PaperStyle.sty) and [Reference.bib](paper/Reference.bib) accompany the unchanged manuscript. [abstract.tex](paper/abstract.tex) is a separate publication abstract and does not change the reference manuscript.

During the original packaging on 2026-09-09–10, the author's working TeX changed at one cross-reference: the end of the corollary proof cites `thm:outcome_determinacy` instead of `thm:main`. The unchanged verification snapshot above is retained. The [reference-corrected snapshot from that packaging](paper/260908main5_current.tex), SHA-256 `ec5c1adae9dcb83d3852d1655828130695e9ddb7a58b5efff0afaddd59d183c1`, is also included. Despite its `_current` filename, it is a historical snapshot, not the current paper. The [exact diff](reports/manuscript-reference-update.patch) confirms that only that cross-reference changed between these two archived files. The original manuscripts were not edited by the packaging task. See the [GitHub packaging note](reports/github-publication.md) for the relationship between the current title and the preserved verification records.

## Main declarations

The three final declarations are in [KM/MainProof.lean](KM/MainProof.lean):

| Declaration | Result |
| --- | --- |
| `KM.outcome_determinacy` | The main construction for player sets with at least two elements. |
| `KM.mainTheoremStatement_proved` | The complete finite-player theorem, including empty and singleton player sets. |
| `KM.corollaryStatement_proved` | At most one KM-robust pure action profile under the same hypotheses. |

The exact propositions are defined in [KM/Targets.lean](KM/Targets.lean) and [KM/Corollary.lean](KM/Corollary.lean). For each admissible game and every ε > 0 and ρ > 0, the main theorem supplies **one finite ε-elaboration E** such that:

- E has the original players and action sets, a common prior, positive marginal probability for every type, and payoffs bounded within E.
- The probability that all players have normal types is at least 1 − ε. A type is normal when its payoff agrees with the original game at every positive-probability state containing that type and every action profile.
- E has at least one Bayesian Nash equilibrium (BNE).
- The supremum of the total-variation distances between the full ex ante action laws of **all pairs of BNE of that same E** is strictly less than ρ.

The action law sums over all states, including added states. Total variation is half the ℓ¹ distance. The theorem gives arbitrarily small outcome diameter; it does not assert equilibrium uniqueness or exact equality of equilibrium outcomes.

The corollary proves **at most one** robust pure profile, without asserting its existence. Its definition of KM robustness quantifies over all admissible elaborations with countable type spaces. The finite E constructed by the main theorem is used within that broader quantification.

Genericity means membership outside the actual set `KM.exceptionalGames`, formed from the manuscript's pure-tie hyperplanes and retained determinant zero sets. [KM/Genericity.lean](KM/Genericity.lean) proves `KM.exceptionalGames_null` for that same set. The final declarations do not take correction, PDE existence, realization, or approximation results as unproved mathematical assumptions; the proof supplies the required results internally.

## Scope and correspondence with the paper

This is a formal proof of the stated main theorem and corollary, together with their required dependencies. It is not a formalization of every statement, remark, or generalization in the manuscript.

In particular, the proof establishes the needed PDE result for smooth compactly supported initial data, the needed stochastic comparison on the actual finite fair-bit information structure with full-history controls, and the feedback realization used by the main construction. Broader manuscript statements for noncompact initial data, arbitrary filtered probability spaces, the full general realization proposition and its part (d), and arbitrary polyhedral complexes are not all formalized in their full generality. These scope limits are not extra premises of the final main theorem. The full Direct Belief Correction statement is proved using the required finite sign-cell geometry.

Some proofs use different arguments from the manuscript. The reports distinguish those alternatives, ordinary omitted arguments made explicit, and a cross-reference typo in the corollary's proof. The unchanged manuscript remains the reference version.

Start with these reports:

| Report | Purpose |
| --- | --- |
| [Verified scope](reports/verified-scope.md) | Precise proved scope and additional manuscript generality. |
| [Declaration map](reports/dependencies.md) | Manuscript labels and locations mapped to Lean declarations. |
| [Mathematical report](reports/mathematical-report.md) | Overview of the construction and proof dependencies, in Japanese. |
| [Issues and alternative arguments](reports/issues.md) | Filled gaps, alternative proofs, and the recorded reference typo. |
| [Final declaration semantic audit](reports/main-proof-declaration-semantic-audit.md) | Expanded theorem statements and comparison with the manuscript. |
| [Original verification record](reports/verification.md) | Historical build and axiom-audit results. |
| [Publication validation](reports/publication-validation.md) | Checks and results for this copied distribution. |

These historical reports were produced during the agent-assisted formalization process. Reports described as “independent” record separate checks within that process; they are not external certification. Human-readable correspondence reports are also distinct from Lean's kernel checking: equivalence of the manuscript's prose and the Lean definitions has not itself been mechanically proved. Early comments or reports may describe obligations that were subsequently discharged; use the final declarations and verified-scope report for the completed result. See the [distribution notes](reports/distribution-notes.md) for copied files, omitted development artifacts, and the location of historical logs.

## Reproduce the verification

The environment is pinned to:

- Lean **4.24.0**, specified in [lean-toolchain](lean-toolchain).
- Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, specified in [lakefile.toml](lakefile.toml).
- The dependency revisions in [lake-manifest.json](lake-manifest.json).

The root `MANIFEST.sha256` records the files in this distribution. On macOS, `shasum -a 256 -c MANIFEST.sha256` checks that those copies are intact. It is a distribution-integrity check, separate from the Lean proof verification below.

With that Lean toolchain and Lake available, run from the package root:

```sh
lake exe cache get
bash scripts/build.sh
```

The first command downloads the pinned dependencies' cache and requires internet access. The build script builds the integrated `KM` library, runs [Audit.lean](Audit.lean), and runs [checks/MainProofIndependentAudit.lean](checks/MainProofIndependentAudit.lean). It writes the results to `logs/` and stops on a failing command. [KM.lean](KM.lean) defines the integrated import scope; including a supplementary check or script in the package does not imply that the build script executes it.

An optional helper is provided for macOS on Apple Silicon:

```sh
bash scripts/bootstrap-macos-arm64.sh
bash scripts/build.sh
```

That helper requires internet access, Git, curl, and a tar installation with zstd support. It downloads the fixed Lean distribution, checks its recorded SHA-256, and retrieves the dependency cache. Its original end-to-end bootstrap was not tested on a fresh machine; consult the publication validation record for any additional testing of this distribution. A successful build using existing dependency caches and a clean installation from downloaded dependencies are different validation scopes.

`Audit.lean` prints the types and transitive axiom dependencies of all imported `KM.*` theorem declarations. It fails if a theorem depends on an axiom other than `propext`, `Classical.choice`, or `Quot.sound`, including `sorryAx`. The independent main check also applies the final results to explicitly expanded statements about one finite E, nonempty BNE, the full outcome-diameter bound, the robustness corollary, and the same exceptional set's nullity. Inspecting the declared mathematical assumptions remains separate from the axiom audit.

The original final integrated audit reported **3,138 `KM.*` theorem declarations** with only the three standard axioms above. This is a historical count of the imported theorem environment, not a count of manuscript theorems or a fresh result for this distribution. Any newly rerun checks, their scope, and their counts belong to [publication-validation.md](reports/publication-validation.md).

## External proof and licensing

The five Lean files in [FixedPointTheorems/](FixedPointTheorems/) contain the Brouwer proof and its dependencies, ported from `harfe/fixed-point-theorems-lean4` commit `770940ddf9878cf61952ed53d910b92bca841838` to the pinned environment. See [Brouwer provenance and port notes](reports/brouwer.md) and the retained [MIT license](FixedPointTheorems/LICENSE). The used proof is checked as part of the Lean dependency chain. The unused Kakutani source is not included in this distribution.

The original software and accompanying documentation are licensed under the [MIT License](LICENSE), copyright (c) 2026 Tetsuya Hoshino. The author's manuscript text in `paper/` is licensed separately under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and the five third-party Brouwer files retain their existing MIT license and harfe attribution. See [LICENSE-STATUS.md](LICENSE-STATUS.md) for the precise scope and file references.
