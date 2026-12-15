"""Check the exact Zenodo release and every indexed TeX span. No code from the archive is run."""
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
import argparse
import io
import json
import zipfile


def check(ok, description):
    if not ok:
        raise ValueError(description)


base = Path(__file__).resolve().parents[1]
record = json.loads((base / "docs/source.json").read_text(encoding="utf-8"))
index = json.loads((base / "docs/statements.json").read_text(encoding="utf-8"))
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("directory", nargs="?", type=Path, help="directory with the original PDF(s) and ZIP")
args = parser.parse_args()
sources = {}
for artifact in record["files"]:
    name = artifact["filename"]
    check(Path(name).name == name, name)
    check(artifact["url"].startswith(f'https://zenodo.org/api/records/{record["id"]}/files/'), name)
    if args.directory:
        data = (args.directory / name).read_bytes()
    else:
        with urlopen(artifact["url"], timeout=180) as response:
            data = response.read(artifact["size"] + 1)
    check(len(data) == artifact["size"] and sha256(data).hexdigest() == artifact["sha256"], name)
    print("Verified", name)
    if name.endswith(".zip"):
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            for path in {row["source"] for row in index}:
                sources[path] = archive.read(path).decode("utf-8").splitlines()
for row in index:
    lines = sources[row["source"]][row["start"] - 1:row["end"]]
    block = "\n".join(lines)
    check(sha256(block.encode()).hexdigest() == row["sha256"], row["number"])
    for delimiter in ("begin", "end"):
        check("\\" + delimiter + "{" + row["env"] + "}" in block, row["number"])
print(f'Verified {len(index)} source spans for {record["doi"]}.')
