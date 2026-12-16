#!/usr/bin/env python3
"""Compare a fresh ordinary Lean run with the repository's module build."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re

from build import GRH, HERE, PINS, ROOT, verify


def read(path):
    return json.loads(path.read_text())


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def wrappers(path):
    text = path.read_text()
    return ['AffineElliott.' + name.removeprefix('AffineElliott.')
            for name in re.findall(r'^theorem ([\w.]+)', text, re.M)]


def statements_and_proofs(path):
    text = path.read_text()
    start = text.index('theorem AffineElliott.nonvanishing')
    return [line for line in text[start:].splitlines()
            if line.strip() and not line.startswith('#print axioms ')]


def check(work):
    module = ROOT / 'ElliottUnconditional.lean'
    direct = read(ROOT / 'docs/registration-axioms.json')
    verify(digest(module) == direct['sources'][module.name], 'Changed module source')
    verify(direct['lean'] == (ROOT / 'lean-toolchain').read_text().strip(), 'Changed Lean')
    package = next(p for p in read(ROOT / 'lake-manifest.json')['packages'] if p['name'] == 'mathlib')
    verify(direct['mathlib'] == package['rev'], 'Changed Mathlib')
    manifest = HERE / 'grh.json'
    names = wrappers(module)
    # Exactly one more "end" closes the public section of the module.
    verify(statements_and_proofs(module) == statements_and_proofs(HERE / 'WeakInverse.lean.in') + ['end'],
           'Wrapper statements or proofs differ between the two builds')
    for suffix, stem in [('', 'PrimeSums'), ('-arrays', 'OneArray'), ('-weak', 'WeakInverse')]:
        template = HERE / (stem + '.lean.in')
        record = read(work / ('verified' + suffix + '.json'))
        used = wrappers(template)
        verify(used and used == names[:len(used)], 'Different declarations in ' + stem)
        expected = {
            'lean': direct['lean'].split(':')[-1],
            'mathlib': direct['mathlib'],
            'repository': PINS['grh'][1],
            'revision': PINS['grh'][2],
            'modules': len(read(manifest)['modules']),
            'manifest_sha256': digest(manifest),
            'source_sha256': digest(template),
            'axioms': {key: direct['axioms'][key] for key in used},
        }
        verify(record == expected, 'Mismatched result for ' + stem)
        print(stem, 'agrees on', len(used), 'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, default=GRH, help='Directory from scripts/grh/build.py')
    check(parser.parse_args().work)
