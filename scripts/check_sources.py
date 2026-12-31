"""Checks of the source files that do not need Lean.

usage: python3 scripts/check_sources.py

1. The Lean files of the project contain no `sorry`, no `axiom` and no other word in FORBIDDEN,
   apart from comments and strings. The program checks/Audit.lean, which no proof uses, may contain
   the words in PROGRAM.
2. KM.lean imports every module in KM/.
3. Every relative link in the Markdown files leads to a file or a folder. If the text of a link to a
   Lean file is the name of a declaration, then the file contains this declaration, on the given
   line if the link has a line number.
4. In each row of the tables, the proofs stand next to their statements. The pairs in the README are
   those in the list `finals` of checks/Audit.lean. Every other pair in docs/proof-map.md has the
   two names that check 2 of checks/Audit.lean compares. The proof map contains every proposition
   `...Statement` of the project.
5. The downloaded packages have the revisions that lake-manifest.json fixes.
"""
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|opaque|unsafe|partial|extern|implemented_by|native_decide|"
    r"set_option|allowUnsafeReducibility|elab|elab_rules|macro|macro_rules|syntax|"
    r"initialize|builtin_initialize|run_cmd|run_elab|run_meta|run_tac|by_elab|addDecl\w*)\b|#eval")
PROGRAM = {"partial", "run_cmd", "addDecl"}
DECLARATION = re.compile(
    r"\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|local)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|instance)\s+([\w.'₀-₉]+)")
LINK = re.compile(r"\[([^\]\[]*)\]\(([^)\s]+)\)")
errors = []
followed = []


def blank_comments(text):
    """The text with comments and string literals replaced by blanks."""
    out, i, depth = list(text), 0, 0

    def blank(start, end):
        for k in range(start, end):
            if out[k] != "\n":
                out[k] = " "

    while i < len(text):
        if text.startswith("/-", i) or (depth and text.startswith("-/", i)):
            depth += 1 if text[i] == "/" else -1
            blank(i, i + 2)
            i += 2
        elif depth:
            blank(i, i + 1)
            i += 1
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            blank(i, end)
            i = end
        elif text[i] == '"':
            end = i + 1
            while text[end] != '"':
                end += 2 if text[end] == "\\" else 1
            blank(i, end + 1)
            i = end + 1
        else:
            i += 1
    if depth:
        errors.append("unterminated comment")
    return "".join(out)


@lru_cache(maxsize=None)
def code(path):
    """The lines of a Lean file without comments and strings."""
    return blank_comments(path.read_text(encoding="utf-8")).split("\n")


@lru_cache(maxsize=None)
def declarations(path):
    """The names that a Lean file declares, without their namespaces, by line number."""
    found = ((number, DECLARATION.match(line)) for number, line in enumerate(code(path), 1))
    return {number: match[1].split(".")[-1] for number, match in found if match}


def full_name(path, name):
    """The name with the namespace of its folder, for example KM.PartA for a file in KM/PartA."""
    return ".".join([*path.relative_to(ROOT).parent.parts, name])


def follow(page, number, label, target):
    """Checks a link. Returns the full name of the declaration if the link names one."""
    where = f"{page}:{number}"
    if re.match(r"\w+:", target) or target.startswith("#"):
        return None
    file, _, fragment = target.partition("#")
    path = ((ROOT / page).parent / file).resolve()
    followed.append(path)
    if not path.exists() or not path.is_relative_to(ROOT):
        errors.append(f"{where}: no file {file}")
        return None
    if path.suffix != ".lean" or not label.startswith("`"):
        return None
    label = label.strip("`")
    name = label.split(".")[-1]
    if fragment:
        found = declarations(path).get(int(fragment[1:])) == name
    else:
        found = name in declarations(path).values()
    if not found:
        errors.append(f"{where}: {label} is not declared in {target}")
    if "." in label and label != full_name(path, name):
        errors.append(f"{where}: {label} is not the full name of a declaration in {file}")
    return full_name(path, name)


# 1
library = [ROOT / "KM.lean"] + sorted((ROOT / "KM").rglob("*.lean"))
library += sorted((ROOT / "FixedPointTheorems").rglob("*.lean"))
checks = sorted((ROOT / "checks").glob("*.lean"))
for path in library + checks:
    for number, line in enumerate(code(path), 1):
        for match in FORBIDDEN.finditer(line):
            if path.name != "Audit.lean" or match[0] not in PROGRAM:
                errors.append(f"{path.relative_to(ROOT)}:{number}: {match[0]}")

# 2
imports = (ROOT / "KM.lean").read_text(encoding="utf-8").split("\n")
modules = {".".join(p.relative_to(ROOT).with_suffix("").parts) for p in (ROOT / "KM").rglob("*.lean")}
if modules != {line.removeprefix("import ") for line in imports if line}:
    errors.append("KM.lean does not import exactly the modules in KM/")

# 3 and 4
pairs = {"README.md": [], "docs/proof-map.md": []}
for page in pairs:
    for number, line in enumerate((ROOT / page).read_text(encoding="utf-8").split("\n"), 1):
        cells = [[follow(page, number, *link) for link in LINK.findall(cell)] for cell in line.split("|")]
        if line.startswith("|"):
            statements = [name for name in cells[-3] if name and name.endswith("Statement")]
            proofs = [name for name in cells[-2] if name and name.endswith("_proved")]
            if len(statements) != len(proofs):
                errors.append(f"{page}:{number}: {len(statements)} statements, {len(proofs)} proofs")
            pairs[page] += zip(statements, proofs)


def proof_of(statement):
    """The name of the theorem that check 2 of checks/Audit.lean compares with the statement."""
    space, _, name = statement.rpartition(".")
    return f"{space}.{name[0].lower()}{name[1:]}_proved"


audit = (ROOT / "checks/Audit.lean").read_text(encoding="utf-8")
finals = re.findall(r"`([\w.]+),\s*`([\w.]+)\)", audit.partition("def finals")[2].partition("]")[0])
if sorted(pairs["README.md"]) != sorted(finals):
    errors.append("the table in README.md differs from the list `finals` in checks/Audit.lean")
for statement, proof in pairs["docs/proof-map.md"]:
    if proof != proof_of(statement) and (statement, proof) not in finals:
        errors.append(f"docs/proof-map.md: {proof} stands next to {statement}")
propositions = {
    full_name(path, name) for path in library for name in declarations(path).values()
    if name.endswith("Statement")}
for statement in sorted(propositions - {statement for statement, _ in pairs["docs/proof-map.md"]}):
    errors.append(f"docs/proof-map.md does not contain {statement}")

# 5
manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
for package in manifest["packages"]:
    folder = ROOT / manifest["packagesDir"] / package["name"]
    result = subprocess.run(["git", "-C", str(folder), "rev-parse", "HEAD"], capture_output=True, text=True)
    if result.stdout.strip() != package["rev"]:
        errors.append(f"{package['name']}: expected revision {package['rev']}")

if errors:
    raise SystemExit("\n".join(errors))
print(f"SOURCE CHECKS PASSED: {len(library) + len(checks)} Lean files, {len(modules)} modules in KM/, "
      f"{len(followed)} links, {len(propositions)} propositions, {len(manifest['packages'])} packages")
