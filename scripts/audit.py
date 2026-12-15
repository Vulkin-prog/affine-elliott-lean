#!/usr/bin/env python3
"""Check all explicitly named public theorems and definitions in the library."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
NAME = tomllib.loads((ROOT / "lakefile.toml").read_text())["name"]

ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def inventory():
    result = {}
    files = [ROOT / (NAME + ".lean"), *sorted((ROOT / NAME).rglob("*.lean"))]
    for f in files:
        src = f.read_text()
        if re.search(r"^\s*(?:axiom|admit|sorry|native_decide)\b", src, re.M):
            raise RuntimeError(f"unapproved source in {f.name}")
        for m in re.finditer(r"^(?:@\[[^\n\]]+\]\s*)?(?:public )?(?:noncomputable )?(theorem|lemma|def|abbrev|instance|inductive|structure)\s+([^\s(\[{]+)", src, re.M):
            kind, name = m.groups()
            stack = []
            for cmd, label in re.findall(r"^(namespace|end) (\S+)", src[:m.start()], re.M):
                if cmd == "namespace":
                    stack.append(label)
                elif stack and stack[-1] == label:
                    stack.pop()
            if not stack:
                raise RuntimeError(f"no namespace for {name}")
            qualified = ".".join(stack + [name])
            if qualified in result:
                raise RuntimeError("duplicate " + qualified)
            result[qualified] = {"kind": kind, "file": str(f.relative_to(ROOT))}
    return result


def audit():
    names = inventory()
    queries = "module\n\nimport AffineElliott\n" + "".join("#print axioms " + n + "\n" for n in names)
    with tempfile.TemporaryDirectory() as d:
        src = Path(d) / "InspectAxioms.lean"
        src.write_text(queries)
        proc = subprocess.run(["lake", "env", "lean", str(src)], cwd=ROOT, text=True, capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stdout + proc.stderr)
    matches = re.findall(r"'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", proc.stdout)
    if len(matches) != len(names) or {n for n, _ in matches} != set(names):
        raise RuntimeError("incomplete audit\n" + proc.stdout)
    for name, axioms in matches:
        used = sorted(a.strip() for a in axioms.split(",") if a.strip())
        if set(used) - ALLOWED:
            raise RuntimeError(f"unexpected axiom in {name} {used}")
        names[name]["axioms"] = used
    return json.dumps(names, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    result = audit()
    if sys.argv[1:] == ["--check"]:
        if result != (ROOT / "docs/library-axioms.json").read_text():
            sys.exit("axiom inventory differs")
        print(len(json.loads(result)), "declarations checked")
    elif not sys.argv[1:]:
        sys.stdout.write(result)
    else:
        sys.exit("usage: python3 scripts/audit.py [--check]")
