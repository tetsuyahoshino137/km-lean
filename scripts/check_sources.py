"""Verify the release source inventory, frozen statements, and Lean source policy."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
SOURCES = "checks/sources.sha256"
MANUSCRIPT = "checks/manuscript.sha256"
MANIFEST_DIGESTS = {
    "KM/V3/TARGETS.sha256": "b2b96d2d4388a89cc68b670d09a2fd722a3f043548b5097d4451b2d81acb6c92",
    "KM/V3/COROLLARY_TARGETS.sha256": "baddc8ed3d2be5f2aaa9372c2886d7f604d28518a6eb1ea745b95e746f496821",
    "checks/reused.sha256": "edf27e5de43d05f7efae8a5f352a4ecdf8d99990a31966b35734b92d945e41ef",
    SOURCES: "a23845692fd6f9ca5d489caea77c140e3a55ecffd6f73ca95fa89a805ddafcb3",
    MANUSCRIPT: "76a33b310a41d219de917517b49b9c2fdf582d5e43fd0f5154262648525cbd2d",
}
GENERATED_DIRS = {".git", ".lake", ".tools", ".cache"}
TOKEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|set_option)\b")
LOCAL_RESOURCE_OPTION = ("KM/V3/PayoffContributions.lean", 179, "set_option maxHeartbeats 600000 in")


def contents(rel):
    path = ROOT / rel
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"Missing file or unexpected symbolic link: {rel}")
    return path.read_bytes()


def manifest(name):
    data = contents(name)
    if sha256(data).hexdigest() != MANIFEST_DIGESTS[name]:
        raise SystemExit(f"Manifest SHA-256 mismatch: {name}")
    entries = {}
    for line in data.decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise SystemExit(f"Malformed entry in {name}: {line}")
        expected, rel = match.groups()
        if Path(rel).is_absolute() or ".." in Path(rel).parts or rel in entries:
            raise SystemExit(f"Invalid or duplicate path in {name}: {rel}")
        entries[rel] = expected
    return entries


def verify_hashes(manuscript_path):
    for name in MANIFEST_DIGESTS:
        entries = manifest(name)
        if name == MANUSCRIPT:
            filename, expected = next(iter(entries.items()))
            if manuscript_path is None:
                print(f"MANUSCRIPT RECORD {filename}: {expected} (file not requested)")
            elif sha256(manuscript_path.read_bytes()).hexdigest() != expected:
                raise SystemExit(f"SHA-256 mismatch for the supplied manuscript; expected {expected}")
            else:
                print(f"MANUSCRIPT PASSED: {filename}")
            continue
        if name == SOURCES:
            actual = {p.relative_to(ROOT).as_posix() for p in project_lean_files()}
            if set(entries) != actual:
                raise SystemExit(f"Lean source inventory mismatch: {sorted(set(entries) ^ actual)}")
        for rel, expected in entries.items():
            if sha256(contents(rel)).hexdigest() != expected:
                raise SystemExit(f"SHA-256 mismatch for {rel} in {name}")
        print(f"CHECKSUMS PASSED {name}: {len(entries)} files")


def lean_code(source):
    """Mask comments and literal text; keep code in {...} string interpolations."""
    masked = list(source)

    def hide(start, end):
        for k in range(start, end):
            if masked[k] != "\n":
                masked[k] = " "

    def scan_string(i, interpolate):
        start = i
        i += 1
        while i < len(source):
            c = source[i]
            if c == "\\":
                i += 2
            elif c == '"':
                hide(start, i + 1)
                return i + 1
            elif interpolate and source.startswith("{{", i):
                i += 2
            elif interpolate and c == "{":
                hide(start, i + 1)
                i = scan(i + 1, in_braces=True)
                start = i
            else:
                i += 1
        raise SystemExit("Unterminated Lean string literal")

    def scan(i, in_braces=False):
        level = 0
        while i < len(source):
            if source.startswith("--", i):
                end = source.find("\n", i)
                end = len(source) if end == -1 else end
                hide(i, end)
                i = end
            elif source.startswith("/-", i):
                start, depth = i, 1
                i += 2
                while i < len(source) and depth:
                    if source.startswith("/-", i):
                        depth += 1
                        i += 2
                    elif source.startswith("-/", i):
                        depth -= 1
                        i += 2
                    else:
                        i += 1
                if depth:
                    raise SystemExit("Unterminated Lean block comment")
                hide(start, i)
            elif source[i] == '"':
                i = scan_string(i, i > 0 and source[i - 1] == "!")
            elif in_braces and source[i] == "}":
                i += 1
                if level == 0:
                    return i
                level -= 1
            else:
                if in_braces and source[i] == "{":
                    level += 1
                i += 1
        return i

    scan(0)
    return "".join(masked)


def project_lean_files():
    found = []
    for directory, subdirs, files in os.walk(ROOT):
        if Path(directory) == ROOT:
            subdirs[:] = [d for d in subdirs if d not in GENERATED_DIRS]
        found.extend(Path(directory, name) for name in files if name.endswith(".lean"))
    return sorted(found)


def verify_code():
    order = subprocess.check_output([sys.executable, str(ROOT / "scripts/build_order.py")], text=True)
    modules = {m.replace(".", "/") + ".lean" for m in order.splitlines()}
    sources = [p.relative_to(ROOT) for p in project_lean_files()]
    libraries = {p.as_posix() for p in sources if p.parts[0] in {"KM", "FixedPointTheorems"}} | {"KM.lean"}
    if modules != libraries:
        raise SystemExit(f"Library modules outside the expected import closure: {sorted(modules ^ libraries)}")
    found_option = False
    errors = []
    for path in sources:
        code = lean_code(contents(path).decode())
        lines = code.splitlines()
        for match in TOKEN.finditer(code):
            line = 1 + code.count("\n", 0, match.start())
            if match.group() == "set_option" and (
                path.as_posix(), line, lines[line - 1].strip()
            ) == LOCAL_RESOURCE_OPTION:
                print(f"RESOURCE OPTION {path}:{line}: {lines[line - 1].strip()}")
                found_option = True
                continue
            errors.append(f"{path}:{line}: {match.group()}")
    if errors:
        raise SystemExit("Forbidden Lean tokens:\n" + "\n".join(errors))
    if not found_option:
        raise SystemExit("Expected resource option is missing")
    print(f"SOURCE AUDIT PASSED: {len(modules)} library modules, {len(sources)} Lean files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manuscript", type=Path, help="also verify a supplied manuscript against its recorded SHA-256")
    args = parser.parse_args()
    verify_hashes(args.manuscript)
    verify_code()
