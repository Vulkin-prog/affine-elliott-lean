#!/usr/bin/env python3
"""Audit the axiom dependencies in the built Solution and unconditional library."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def read(name):
    return (ROOT / name).read_text(encoding='utf-8')


def verify(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def audit():
    cfg = json.loads(read('comparator.json'))
    verify(set(cfg['permitted_axioms']) == ALLOWED, 'Changed axiom policy')
    challenge = cfg['challenge_module']
    solution = cfg['solution_module']
    namespace = 'AffineElliott.Registration.'
    targets = cfg['theorem_names']
    verify(len(targets) == len(set(targets)) > 0, 'Empty or duplicate target set')
    for module in (challenge, solution):
        src = read(module+'.lean')
        declared = re.findall(r'^theorem (\w+)', src, re.M)
        verify([namespace + n for n in declared] == targets, 'Unexpected theorems in '+module)
        if module == challenge:
            verify(len(src.encode()) <= 100*1024 and len(src.splitlines()) <= 1000,
                   'Challenge exceeds size limit')
            imports = re.findall(r'^(?:public )?import (\S+)', src, re.M)
            verify(imports and all(i.startswith("Mathlib.") for i in imports), 'Unexpected challenge import')
            verify(src.count('by sorry') == len(targets), 'Unexpected challenge placeholders')
        else:
            verify(challenge not in src, 'Challenge imported into Solution')
    render = json.loads(read('docs/rendering.json'))
    verify(render['statement_names'] == targets and render['statements_found'] == len(targets),
           'Stale rendering targets')
    for path, key in [(challenge+'.lean', 'statement_sha256'), ('formalization.yaml', 'formalization_sha256')]:
        verify(render[key] == sha256((ROOT/path).read_bytes()).hexdigest(), 'Stale rendering for '+path)
    base = ['AffineElliott.' + n.removeprefix('AffineElliott.')
            for n in re.findall(r'^theorem ([\w.]+)', read('ElliottUnconditional.lean'), re.M)]
    verify(base and base[0] == 'AffineElliott.nonvanishing'
           and all(n.endswith('_unconditional') for n in base[1:]), 'Missing base proof')
    ext = ['AffineElliott.'+n for n in re.findall(r'^theorem ([\w.]+)', read('ElliottExtensions.lean'), re.M)]
    verify(ext and all(n.endswith('_unconditional') for n in ext), 'Extension proof missing')
    names = ['New.grh', *base, *ext, *targets]
    verify(len(set(names)) == len(names), 'Duplicate declaration')
    query = 'module\n\nimport ElliottUnconditional\nimport ElliottExtensions\nimport '+solution+'\n\n'
    query += ''.join('#print axioms '+n+'\n' for n in names)
    with TemporaryDirectory() as d:
        f = Path(d)/'InspectRegistration.lean'
        f.write_text(query, encoding='utf-8')
        proc = subprocess.run(['lake','env','lean','--trust=0','-j1',str(f)], cwd=ROOT,
                              capture_output=True, text=True)
    verify(proc.returncode == 0, proc.stdout + proc.stderr)
    hits = re.findall(r"'(\S+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      proc.stdout)
    verify(len(names) == len(hits) and set(names) == {n for n, _ in hits}, 'Incomplete Lean output')
    result = {}
    for n, text in hits:
        axioms = sorted(s.strip() for s in text.split(',') if s.strip())
        verify(set(axioms) <= ALLOWED, f'{n} has unexpected dependencies {axioms}')
        result[n] = axioms
    return json.dumps({
        'lean':read('lean-toolchain').strip(),
        'mathlib':next(p['rev'] for p in json.loads(read('lake-manifest.json'))['packages']
                       if p['name']=='mathlib'),
        'sources':{x:sha256((ROOT/x).read_bytes()).hexdigest() for x in [
            challenge+'.lean', solution+'.lean', 'comparator.json', 'ElliottUnconditional.lean',
            'scripts/grh/modules.json', 'ElliottExtensions.lean', 'formalization.yaml']},
        'targets':targets,
        'axioms':result,
    }, sort_keys=True, indent=2, ensure_ascii=False) + '\n'


if __name__ == '__main__':
    text = audit()
    if sys.argv[1:] == ['--check']:
        verify(text == read('docs/registration-axioms.json'), 'Axiom inventory differs')
        print("Axiom checks passed for all registration targets, New.grh and all unconditional wrappers.")
    elif not sys.argv[1:]:
        print(text, end='')
    else:
        sys.exit('usage: python3 scripts/check_registration.py [--check]')
