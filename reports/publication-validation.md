# Publication-copy validation — 2026-09-10 (JST)

## Result

**PASS for the copied integrated Lean proof and the final-statement check.** The copied `scripts/build.sh` completed with exit code 0 using Lean 4.24.0. Its integrated axiom audit reported **3,138 `KM.*` theorem declarations**, all with transitive axiom dependencies contained in `propext`, `Classical.choice`, and `Quot.sound`. The final main theorem, corollary, and the same exceptional set's nullity were included. This is a new execution on the distribution's proof sources, separate from the historical logs.

The commands actually executed by that script were:

```sh
lake env lean --version
lake build KM
lake env lean Audit.lean
lake env lean checks/MainProofIndependentAudit.lean
```

The final check applies the declarations to expanded statements using the project's definitions, including a single finite elaboration, nonempty BNE, the full outcome-diameter supremum, the robustness corollary, and exceptional-set nullity. It does not mechanically prove equivalence between English/TeX prose and those definitions.

## Build conditions

The run started on 2026-09-09 and finished on 2026-09-10, Japan Standard Time. An isolated copy of the package was used. Its project build directory `.lake/build` did not exist when the run started: no previously compiled `KM` or `FixedPointTheorems` proof artifacts were supplied. Those project sources were rebuilt. The already installed official Lean 4.24.0 executable was used. Existing upstream dependency source trees and build caches were copied using copy-on-write filesystem copies; they were not hard-linked or symlinked back to the original project. All nine dependency Git HEADs matched `lake-manifest.json`, including Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

This was **not** a test of downloading and bootstrapping every dependency on a new machine. The optional bootstrap script was syntax-checked, but its full download workflow was not rerun. In addition to the standard build script, all 24 supplementary `scripts/*.lean` files and the other five `checks/*.lean` files were each executed with `lake env lean <file>`, using at most two concurrent processes. **All 29 passed**, and their source hashes were unchanged. Together with the 261 rebuilt local library modules, `Audit.lean`, and `MainProofIndependentAudit.lean`, this accounts for all 292 included Lean files. The standard public build script itself still executes the integrated build, the main axiom audit, and the final-statement check; the additional 29 executions are documented separately.

The build emitted 288 compiler/linter warning messages (for example, unused variables or simplification arguments). The build and final checks had no verification errors. No source edits were made to silence warnings.

## Source and package integrity

- All 292 included Lean source files match the original project byte for byte.
- All 255 included `KM/` modules are in the local import closure of `KM.lean`; the retained local graph has no missing imports. The five required external Brouwer files are included with their original MIT license.
- The fixed configuration/license files and three reference manuscript files also match their originals: 299 proof/configuration/license/manuscript files in total were hash-compared in the publication folder, isolated build folder, and original snapshot.
- All 387 recorded original input files still existed after the run. 386 had unchanged hashes. The one external update was the working manuscript's already identified cross-reference correction, observed while this packaging task was running. This task neither edited nor deleted original files. The unchanged verification snapshot is preserved as `paper/260908main5.tex`; the updated copy is included as `paper/260908main5_current.tex`, with [the exact one-line diff](manuscript-reference-update.patch).
- Both supplied shell scripts pass shell syntax checks. Public README links and local Markdown targets were checked.
- Machine-specific paths were normalized only in copied documentation/logs. Distribution adjustments are listed in [distribution-notes.md](distribution-notes.md).
- The root `MANIFEST.sha256` is the integrity manifest for this publication folder; original manifests in `reports/` remain historical records.

The reference manuscript SHA-256 is `602ae3eeb9de33fdc325ec2948426452aa7349307a46122a0366ce1436bbc806`. The updated copy has SHA-256 `ec5c1adae9dcb83d3852d1655828130695e9ddb7a58b5efff0afaddd59d183c1` and changes only the final corollary-proof reference from `thm:main` to `thm:outcome_determinacy`. No statement, formula, or Lean code changed. `paper/abstract.tex` is a separate new draft; it was not inserted into either manuscript.

## Evidence

- [Lean version](../verification/publication-run/lean-version.log)
- [Integrated source rebuild](../verification/publication-run/build.log)
- [Axiom and assumption audit](../verification/publication-run/axiom-and-assumption-audit.log)
- [Expanded final-statement check](../verification/publication-run/main-proof-independent-audit.log)
- [Run result](../verification/publication-run/result.json)
- [Pinned dependency comparison](../verification/publication-run/dependency-revisions.json)
- [All 29 supplementary checks, with per-file log paths](../verification/supplementary/results.json)

The human-readable mathematical correspondence reports were produced during the earlier formalization process. This packaging run adds reproducibility and file-integrity checks; it is not a new independent mathematical audit of the whole paper.
