#!/usr/bin/env python3
"""Verify the vendored prime estimates against the upstream source digests."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
record = json.loads((root/"docs/prime-source.json").read_text())
pin = "eb022d3b81880c295389e55757edebb56e03eb8d"
if record["commit"] != pin:
    sys.exit("Unexpected revision")
known = set()
for name, row in record["modules"].items():
    path = Path(*name.split(".")).with_suffix(".lean")
    if path.parts[0] not in {"Chowla", "ErdosGRH"} or ".." in path.parts:
        sys.exit("Unexpected location")
    source = (root/path).read_bytes()
    if not row["original_sha256"] == row["lean_sha256"] == hashlib.sha256(source).hexdigest():
        sys.exit("Digest mismatch for " + name)
    if len(sys.argv) == 2:
        original = subprocess.check_output(["git", "show", pin+":"+path.as_posix()], cwd=sys.argv[1])
        if original != source:
            sys.exit("Upstream mismatch for " + name)
    known.add(root/path)
found = {f for d in ("Chowla", "ErdosGRH") for f in (root/d).rglob("*.lean")}
if known != found:
    sys.exit("Incomplete manifest")
print(len(found), "prime estimate modules verified")
