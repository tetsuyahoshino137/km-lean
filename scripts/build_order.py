"""List local Lean modules in dependency order for a memory-bounded build."""
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent.parent
seen = set()

def visit(module):
    if module in seen:
        return
    src = root / (module.replace(".", "/") + ".lean")
    if not src.is_file():
        return
    seen.add(module)
    for line in src.read_text().splitlines():
        match = re.fullmatch(r"import\s+([\w.]+)", line)
        if match:
            visit(match.group(1))
    print(module)

for target in sys.argv[1:] or ["KM"]:
    visit(target)
