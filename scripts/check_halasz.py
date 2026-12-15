#!/usr/bin/env python3
"""Check the Halász port. Pass an optional checkout of openai/math to replay it."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
ROOT=Path(__file__).resolve().parents[1]
PIN = '0a7d702ba75db81ba09de7600adeefcd637588c1'
def capture(*args,cwd=None):
    return subprocess.check_output(args,text=True,cwd=cwd).strip()

def verify(cond,message):
    if not cond:
        raise RuntimeError(message)

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def path(m):
    verify(re.fullmatch(r'[\w.]+',m) and '..' not in m,'Unexpected module name')
    return Path(m.replace('.','/')+'.lean')

def imports(src):
    return list(dict.fromkeys(re.findall(r'^(?:public )?import +([\w.]+)',src,re.M)))

def base_module(src):
    deps = imports(src)
    src = re.sub(r'^import +[\w.]+[^\n]*\n','',src,flags=re.M).strip()
    lines = ['module','','/- Adapted to Lean 4.37.0-rc2 from the OpenAI math release 0a7d702b.',
             '   See the accompanying provenance record for upstream sources and authors. -/']
    lines += ['public import '+dep for dep in deps]
    lines += ['','set_option autoImplicit false','set_option maxHeartbeats 800000','@[expose] public section','']
    lines += [line.rstrip() for line in src.splitlines()]
    return '\n'.join(lines)+'\n'

def extra_sources(src):
    # These are complete new-file hunks, supplied in the pinned upstream patches.
    # Only the selected Erdos970 paths are read. No setup actions from upstream are run.
    result = {}
    for lib in ('PrimeNumberTheoremAnd','StrongPNT'):
        patch = (src/'lean/patches'/(lib+'-lean4341.patch')).read_text()
        for block in patch.split('diff --git ')[1:]:
            name = block.splitlines()[0].split(' ')[0][2:]
            if not name.startswith(lib+'/Erdos970/'):
                continue
            lines=block.splitlines()
            start=next(i for i,s in enumerate(lines) if s.startswith('@@ '))
            verify('--- /dev/null' in lines and all(s.startswith('+') for s in lines[start+1:]),
                   'Unexpected patch format in '+name)
            result[name]='\n'.join(line[1:] for line in lines[start+1:])+'\n'
    return result


def main():
    db=json.loads((ROOT/'THIRD_PARTY/OAI/halasz.json').read_text())
    source=Path(sys.argv[1]) if len(sys.argv)>1 else None
    if source is not None:
        verify(capture('git','rev-parse','HEAD',cwd=source)==PIN,'Wrong source revision')
        extra=extra_sources(source)
    pending=['OAI.NumberTheory.TwoPoint.Halasz.HalaszMeanValue']
    done=set()
    while pending:
        m=pending.pop()
        if m in done:
            continue
        done.add(m)
        rel=path(m)
        row=db[m]
        code=(ROOT/rel).read_text()
        verify(digest(code)==row['output'],'Port digest mismatch for '+m)
        if source is not None:
            data=(source/'lean'/rel).read_text() if m.startswith('OAI.') else extra[str(rel)]
            verify(digest(data)==row['input'],'Upstream digest mismatch for '+m)
            lines=base_module(data).splitlines(True)
            for start,stop,new in reversed(row.get('edits',[])):
                lines[start:stop]=new
            verify(''.join(lines)==code,'Adaptation mismatch for '+m)
        pending.extend(x for x in imports(code) if not x.startswith(
            ('Mathlib','Lean.','Batteries','Std.','Aesop')))
    found={f for d in ('OAI/NumberTheory','PrimeNumberTheoremAnd','StrongPNT')
           for f in (ROOT/d).rglob('*.lean')}
    verify(done==set(db) and found=={ROOT/path(m) for m in done},'Incomplete coverage')
    print(len(done),'modules checked for the mean-value estimate')


if __name__=='__main__':
    main()
