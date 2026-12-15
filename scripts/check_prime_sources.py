#!/usr/bin/env python3
"""Verify the vendored proofs against the upstream source digests."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
record = json.loads((root/"docs/prime-source.json").read_text())
more = json.loads((root/"docs/divisor-source.json").read_text())
if more["commit"] != record["commit"]:
    sys.exit("Incompatible revisions")
record["modules"].update(more["modules"])
arrays = json.loads((root/"docs/array-source.json").read_text())
if (arrays["commit"] != record["commit"] or arrays["repository"] != record["repository"]
        or record["modules"].keys() & arrays["modules"].keys()):
    sys.exit("Incompatible or overlapping array manifest")
record["modules"].update(arrays["modules"])
pin = "eb022d3b81880c295389e55757edebb56e03eb8d"
if record["commit"] != pin:
    sys.exit("Unexpected revision")
known = set()
for name, row in record["modules"].items():
    path = Path(*name.split(".")).with_suffix(".lean")
    if path.parts[0] not in {"Chowla", "ErdosGRH", "OAI"} or ".." in path.parts:
        sys.exit("Unexpected location")
    source = (root/path).read_bytes()
    if not row["lean_sha256"] == hashlib.sha256(source).hexdigest():
        sys.exit("Digest mismatch for " + name)
    status = row.get("status", "unchanged")
    if status not in {"new", "compatibility", "adapted", "unchanged"}:
        sys.exit("Unknown source status for " + name)
    if status == "new" and row["original_sha256"] is not None:
        sys.exit("Unexpected original for " + name)
    if status in {"adapted", "compatibility"} and not source.startswith(b"/- Modified "):
        sys.exit("Missing change notice on " + name)
    if len(sys.argv) == 2 and status != "new":
        original = subprocess.check_output(["git", "show", pin+":"+path.as_posix()], cwd=sys.argv[1])
        if hashlib.sha256(original).hexdigest() != row["original_sha256"]:
            sys.exit("Upstream hash mismatch for " + name)
        if name == "Chowla.Divisors.Tags":
            original = b"\n".join(line.rstrip() for line in original.split(b"\n"))
            source = source.split(b"\n", 1)[1]
        if status == "unchanged" and original != source:
            sys.exit("Upstream mismatch for " + name)
    known.add(root/path)
found = {f for d in ("Chowla", "ErdosGRH", "OAI/Combinatorics") for f in (root/d).rglob("*.lean")}
if known != found:
    sys.exit("Incomplete manifest")
print(len(found), "modules verified across the three manifests")
