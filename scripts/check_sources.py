"""Verify the release source inventory, frozen statements, and Lean source policy."""
import argparse
import json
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
    "KM/Nested/TARGETS.sha256": "3138a55d7a4812db6b2e24b1c641450dbd1f7ba4bef900a9c7d27fb9f4424b11",
    "checks/reused.sha256": "9393464d375a53b7ce2cc76d7fea08c80c874e8d961957ea2edd570678879b51",
    SOURCES: "ffc3f016d3f2e12f2abd103da70e4b8813a9eb4a8be94a80d351520bd929ce7e",
    MANUSCRIPT: "7b7355e745aa2c53b7757c78589fca1088e043e3b2797097be1d31b298e2da10",
}
GENERATED_DIRS = {".git", ".lake", ".tools", ".cache"}
TOKEN = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|opaque|set_option|set_heartbeat|allowUnsafeReducibility)\b")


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
    main = subprocess.check_output([sys.executable, str(ROOT / "scripts/build_order.py"),
                                    "KM.Nested.Main"], text=True).splitlines()
    if not main or main[-1] != "KM.Nested.Main" or set(main).intersection({
            "KM.V3.CorollaryTargets", "KM.V3.Null", "KM.Nested.Corollary"}):
        raise SystemExit("Invalid standalone Theorem 1 closure")
    print(f"STANDALONE MAIN: {len(main)} library modules")
    allowed = {"KM.V3.MainTargets", "KM.V3.Null", "KM.V3.CorollaryTargets", "KM.V3.ProductMarginal"}
    errors = []
    for path in sources:
        code = lean_code(contents(path).decode())
        for line in code.splitlines():
            if re.match(r"^\s*import\b", line):
                m = re.fullmatch(r"import ([\w.]+)", line.rstrip())
                if not m:
                    errors.append(f"{path}: unsupported import: {line}")
                    continue
                mod = m[1]
                if mod.startswith("KM.V4") or (mod.startswith("KM.V3") and mod not in allowed):
                    errors.append(f"{path}: disallowed import {mod}")
        for match in TOKEN.finditer(code):
            line = 1 + code.count("\n", 0, match.start())
            errors.append(f"{path}:{line}: {match.group()}")
    if errors:
        raise SystemExit("Forbidden Lean tokens:\n" + "\n".join(errors))
    print(f"SOURCE AUDIT PASSED: {len(modules)} library modules, {len(sources)} Lean files")


def verify_references():
    for rel, expected, copies in [
        ("KM/Nested/Corollary.lean", "162a01d954b1e3a9590f1d8e35f682a0e40f5f0c6b504a0fbf29ac4e03bda4ea", 4),
        ("checks/Expanded.lean", "c06f03b13184cfb488bc3e15ec91cdbd376cfae7e60675233776af425bc4ffce", 1),
        ("checks/CorollaryExpanded.lean", "a6ae303dbce7c8ac2a4e37097831a791196601640ee087100222a7ba4fb8eab8", 3),
    ]:
        data = contents(rel)
        if data.count(b"KM.Nested") != copies or sha256(data.replace(b"KM.Nested", b"KM.V4")).hexdigest() != expected:
            raise SystemExit(f"Unexpected change beyond the reference substitutions: {rel}")
        print(f"REFERENCE CHECK PASSED {rel}")


def verify_packages():
    if sha256(contents("lakefile.toml")).hexdigest() != "bd2d857326e581581650eda6850df609afac372e4efae28187e65eb42539cddf":
        raise SystemExit("Lake configuration mismatch")
    manifest_data = json.loads(contents("lake-manifest.json"))
    for pkg in manifest_data["packages"]:
        directory = ROOT / manifest_data["packagesDir"] / pkg["name"]
        rev = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        if rev != pkg["rev"]:
            raise SystemExit(f"{pkg['name']}: unexpected revision {rev}")
        print(f"PACKAGE {pkg['name']} {rev}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manuscript", type=Path, help="also verify a supplied manuscript against its recorded SHA-256")
    args = parser.parse_args()
    verify_hashes(args.manuscript)
    verify_packages()
    verify_references()
    verify_code()
