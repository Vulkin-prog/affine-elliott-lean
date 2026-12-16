
#!/usr/bin/env python3
"""Check the exact PaperLib sources and replay the local line edits in memory."""
import argparse
import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
FOLDER = Path("PaperLib/Dynamics/NilfactorGowers")
MANIFEST = json.loads(Path(__file__).with_name("malcev.json").read_text())
BASE = "https://raw.githubusercontent.com/google-deepmind/formal-papers/"


def check(name, item, source):
    path = FOLDER / name
    if source is None:
        with urlopen(BASE + MANIFEST["commit"] + "/" + path.as_posix(), timeout=90) as f:
            raw = f.read()
    else:
        raw = (source / path).read_bytes()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if blob != item["blob"] or hashlib.sha256(raw).hexdigest() != item["source"]:
        raise ValueError(f"Wrong upstream file {path}")
    lines = raw.decode().splitlines(keepends=True)
    for start, stop, text in reversed(item["edits"]):
        lines[start:stop] = [text]
    adapted = "".join(lines).encode()
    if hashlib.sha256(adapted).hexdigest() != item["port"] or adapted != (ROOT / path).read_bytes():
        raise ValueError(f"Port mismatch in {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Root of a local checkout of formal-papers")
    args = parser.parse_args()
    files = MANIFEST["files"]
    if set((ROOT / "PaperLib").rglob("*.lean")) != {ROOT / FOLDER / name for name in files}:
        raise ValueError("Unexpected PaperLib source inventory")
    for name, item in files.items():
        check(name, item, args.source)
    print(f"Reproduced {len(files)} modules from google-deepmind/formal-papers {MANIFEST['commit']}")
