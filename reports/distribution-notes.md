# Distribution and historical records

This publication folder was assembled on 2026-09-09 using copies. The original working project and the original manuscript files were not edited or deleted. All included Lean source files, pinned dependency settings, third-party license, and the three reference manuscript files are byte-for-byte copies. `paper/abstract.tex` is a separate new abstract.

The public README, Japanese publication note, licensing-status note, and `.gitignore` are new. The copied build script adds execution of `checks/MainProofIndependentAudit.lean` after the integrated build and axiom audit. No mathematical proof code was changed.

The `reports/` directory preserves the formalization process reports, including intermediate statuses. For publication, machine-specific absolute manuscript/project paths in those reports and the copied final logs were replaced by package-relative names. Mathematical text and recorded numerical results were not updated to imply new testing. The selected final original logs are under `verification/original-run/`. Other historical logs and vendor reference trees mentioned in reports are not included; they are not build dependencies.

The original `final-source-sha256.txt` and `final-verification-sha256.txt` are historical manifests of the working project, including some files or generated binaries omitted here. They are not manifests of this release. Use the root `MANIFEST.sha256` to check the present distribution.

Excluded non-dependencies: `KM/MildHessianBCF.lean`, `KM/QuantileExtensionJointTV.lean`, the reference-only `FixedPointTheorems/kakutani.lean`, and `scripts/mild_hessian_audit.lean`, which imports the excluded draft. Scratch files, unused vendor trees, intermediate logs, downloaded toolchains, package caches, and generated build artifacts are also omitted. The retained source import graph is checked separately; successful integrated checking applies to the imported declarations, not to every historical research attempt.

See `publication-validation.md` for checks newly performed on this distribution, distinguished from the historical reports. No GitHub or SSRN publication was performed in preparing this folder.
