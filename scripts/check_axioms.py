from pathlib import Path
import re

import sys
report = Path(sys.argv[1]).read_text()
if "AUDIT PASSED:" not in report:
    raise SystemExit("Audit pass marker is missing")
expected = {"propext", "Classical.choice", "Quot.sound"}
roots = [
    "mainTheoremStatement_proved",
    "nullStatement_proved",
    "finiteRobustDistributionUniqueStatement_proved",
    "robustDistributionUniqueStatement_proved",
    "robustMixedProfileUniqueStatement_proved",
]
for root in roots:
    ns = "V3" if root == "nullStatement_proved" else "Nested"
    pattern = rf"'KM\.{ns}\.{root}' depends on axioms:\s*\[([^\]]*)\]"
    found = re.search(pattern, report)
    if not found or {name.strip() for name in found.group(1).split(",")} != expected:
        raise SystemExit(f"Unexpected or missing axiom list for KM.{ns}.{root}")
print("FINAL AXIOMS PASSED for the five final declarations.")
