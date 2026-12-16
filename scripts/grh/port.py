#!/usr/bin/env python3
"""Verify the Lake port of the Dirichlet nonvanishing proof.

By default this is a local integrity and dependency check. With --source,
also authenticate the pre-port sources and replay both transformations in a
temporary directory. Neither mode changes the checked-in Lean sources.
"""
import argparse
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from build import HERE, ROOT, PINS, digest, manifest, path, regenerate, source, verify

BASE = "/- Modified in affine-elliott-lean for Lean 4.37.0-rc2, Mathlib and module visibility. See NOTICE. -/\n"
PORT = HERE / 'modules.json'


def as_module(ordinary, modules):
    imports, body = ordinary.split('\n\n', 1)
    lines = []
    for line in imports.splitlines():
        op, name = line.split(' ', 1)
        name = name.strip()
        verify(op == 'import' and (name in modules or name.startswith('Mathlib')), 'Invalid import ' + line)
        lines.append('public import ' + ('AffineGRH.' if name in modules else '') + name)
    result = BASE + 'module\n\n' + '\n'.join(lines) + '\n\n@[expose] public section\n\n' + body
    return '\n'.join(x.rstrip() for x in result.splitlines()).rstrip() + '\n'


def native_proof():
    source_text = (HERE/'WeakInverse.lean.in').read_text()
    imports, body = source_text.split('/-! Compose the two checked proofs outside the default dependency graph. -/')
    imports = imports.replace('import ', 'public import ').replace('public import New.Main', 'public import AffineGRH.New.Main')
    body = re.sub(r'^#print axioms [^\n]+\n', '', body, flags=re.M).strip()
    body = re.sub(r'\n{3,}', '\n\n', body)
    return ('module\n\n' + imports.rstrip() + '\n\n'
            '/-! # Affine correlations with the Dirichlet nonvanishing theorem discharged -/\n'
            'public section\n\n' + body + '\n\nend\n')


def verify_modules(db):
    recorded = json.loads(PORT.read_text())
    check = recorded['modules']
    verify(recorded['ordinary_sha256'] == digest((HERE/'grh.json').read_bytes()), 'Stale parent manifest')
    verify(set(check) == set(db), 'Module list mismatch')
    root = ROOT / 'AffineGRH'
    verify({f.relative_to(root) for f in root.rglob('*.lean')} == {path(n) for n in db},
           'Extra or missing module')
    edges = {}
    for name, row in check.items():
        f = root / path(name)
        txt = f.read_text()
        verify(f.read_bytes() == txt.encode() and digest(txt) == row['sha256'], 'Stale port of ' + name)
        verify(txt.startswith(BASE + 'module\n'), 'Bad header in ' + name)
        edges[name] = re.findall(r'^public import AffineGRH\.([^\s]+)', txt, re.M)
    # All vendored module imports belong to the upstream proof closure.
    todo = [PINS['grh'][0]]
    seen = set()
    while todo:
        n = todo.pop()
        if n not in seen:
            verify(n in edges, 'Unknown module ' + n)
            seen.add(n)
            todo.extend(edges[n])
    verify(seen == set(db), 'Unused modules')
    print(f"Verified the {len(check)} vendored Lean modules and the import closure.")
    return check


def replay(db, check, src, work):
    regenerate(work, src, db)
    for name, row in check.items():
        text = (work/'src'/path(name)).read_text()
        baseline = as_module(text, db)
        lines = baseline.splitlines(keepends=True)
        for start, count, replacement in reversed(row.get('replace_lines', [])):
            lines[start:start+count] = [replacement]
        verify(digest(''.join(lines)) == row['sha256'], 'Second-stage mismatch for ' + name)
    print('Replayed both source transformations.')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--source', type=Path, help='Upstream checkout at the revision in grh.json')
    args = ap.parse_args()
    db = manifest('grh')
    check = verify_modules(db)
    verify(native_proof() == (ROOT / 'ElliottUnconditional.lean').read_text(),
           'Mismatch between the two versions of the unconditional statements')
    if args.source is not None:
        with TemporaryDirectory() as d:
            work = Path(d)
            replay(db, check, source(work, args.source.resolve(), 'grh'), work)


if __name__ == '__main__':
    main()
