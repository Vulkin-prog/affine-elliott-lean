#!/usr/bin/env python3
"""Reproduce the port of New.Main. Run under lake env from the repository root."""
import argparse
import concurrent.futures as cf
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
GRH = ROOT / '.lake' / 'grh'
MATHLIB = '0c200c9b54fe785fbaeea52be8f47c60245788bc'
PINS = {'grh': ('New.Main', 'https://github.com/Goldbach-Proofs/binary-goldbach-chowla',
                'ed8973cdab5372e520a9be0f301d96791eddc615')}
GRH_OPTIONS = ['-j1', '--tstack=400000', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
               '-DmaxSynthPendingDepth=3', '-DmaxHeartbeats=4000000', '-Dpp.unicode.fun=true']


def verify(test, why):
    if not test:
        raise RuntimeError(why)


def capture(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def digest(s):
    return hashlib.sha256(s if isinstance(s, bytes) else s.encode()).hexdigest()


def path(name):
    verify(re.fullmatch(r"[\w.']+", name) and '..' not in name, 'Invalid module name')
    return Path(*name.split('.')).with_suffix('.lean')


def manifest(which):
    _, REPO, PIN = PINS[which]
    verify('version 4.37.0-rc2' in capture('lean','--version'), 'Wrong Lean toolchain')
    verify(capture('git','rev-parse','HEAD',cwd=ROOT/'.lake/packages/mathlib') == MATHLIB,
           'Mathlib revision mismatch')
    data = json.loads((HERE/(which+'.json')).read_text(encoding='utf8'))
    verify(data['commit'] == PIN and data['repository'] == REPO, 'Wrong port manifest')
    return data['modules']


def source(work, src, which):
    _, REPO, PIN = PINS[which]
    if src is None:
        src = work/'upstream'
        if not (src/'.git').exists():
            src.mkdir(parents=True, exist_ok=True)
            subprocess.run(['git','init','--quiet'], check=True, cwd=src)
        if subprocess.run(['git','cat-file','-e',PIN+'^{commit}'], cwd=src,
                          stderr=subprocess.DEVNULL).returncode:
            subprocess.run(['git','fetch','--depth=1',REPO+'.git',PIN], check=True, cwd=src)
        # Populate only a new checkout. Never switch an existing working tree.
        if subprocess.run(['git','rev-parse','--verify','--quiet','HEAD'], cwd=src,
                          stdout=subprocess.DEVNULL).returncode:
            subprocess.run(['git','checkout','--quiet','--detach',PIN], cwd=src, check=True)
    verify(capture('git','rev-parse','HEAD',cwd=src) == PIN, 'Wrong revision of upstream')
    return src


def regenerate(work, src, db):

    for name, row in db.items():
        f = src/row['file']
        verify(f.resolve().is_relative_to(src.resolve()), 'Invalid input path')
        raw = f.read_bytes()
        verify(digest(raw) == row['original_sha256'], 'Input mismatch for '+name)
        txt = raw.decode('utf8').replace('\r\n','\n').replace('\r','\n')
        lines = txt.splitlines(keepends=True)
        for start, length, replacement in reversed(row.get('replace_lines', [])):
            lines[start:start+length] = [replacement]
        txt = ''.join(lines)
        verify(digest(txt) == row['lean_sha256'], 'Port mismatch for '+name)
        target = work/'src'/path(name)
        target.parent.mkdir(exist_ok=True, parents=True)
        if not target.exists() or target.read_bytes() != txt.encode():
            target.write_bytes(txt.encode())
    print('Reconstructed and verified', len(db), 'modules in', work, flush=True)


def checked_graph(work, db, which):
    TOP = PINS[which][0]
    graph = {}
    for name, row in db.items():
        code = (work/'src'/path(name)).read_bytes()
        verify(digest(code) == row['lean_sha256'], 'Wrong generated file '+name)
        deps = re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+([\w.]+)', code.decode(), re.M)
        graph[name] = {x for x in deps if not x.startswith('Mathlib')}
        verify(graph[name] <= db.keys(), 'Unlisted dependency '+name)
    seen = set()
    pending = [TOP]
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(graph[n])
    verify(seen == db.keys(), 'Unexpected dependency closure')
    return graph


def build(work, graph, jobs, which):
    options = GRH_OPTIONS
    out, src, logs = work/'build', work/'src', work/'logs'
    for p in [out, logs]:
        p.mkdir(exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(out)+os.pathsep+env.get('LEAN_PATH','')
    def obj(name):
        return out/path(name).with_suffix('.olean')
    def compile_one(name):
        dest = obj(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        log = logs/(name+'.log')
        with log.open('w') as f:
            r = subprocess.run(['lean',*options,'-o',str(dest),str(path(name))],
                               stdout=f, stderr=subprocess.STDOUT,cwd=src,env=env)
        if r.returncode:
            if dest.exists():
                dest.replace(dest.with_suffix('.incomplete'))
            raise RuntimeError('Compilation failed, see '+str(log))
    def ready(n):
        files = [src/path(n)] + [obj(d) for d in graph[n]]
        return obj(n).exists() and obj(n).stat().st_mtime_ns >= max(f.stat().st_mtime_ns for f in files)
    def large(n):
        return (src/path(n)).stat().st_size > 250000
    children = {n: set() for n in graph}
    for n, deps in graph.items():
        for d in deps:
            children[d].add(n)
    @lru_cache(None)
    def rank(n):
        return 1 + max([rank(k) for k in children[n]]+[0])
    done, busy = set(), {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) != len(graph):
            opts = sorted((n for n in graph if n not in done and n not in busy.values()
                           and graph[n] <= done), key=lambda n: (-rank(n),n))
            cached = False
            for name in opts:
                if ready(name):
                    done.add(name)
                    cached = True
                    continue
                if len(busy) >= jobs:
                    break
                if large(name) and any(large(other) for other in busy.values()):
                    continue
                print('Compiling', name, flush=True)
                busy[pool.submit(compile_one,name)] = name
            if cached:
                continue
            verify(busy, 'Dependency cycle')
            for future in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
                future.result()
                done.add(busy.pop(future))
    print('Complete:',len(done),'upstream Lean modules',flush=True)


def check_objects(work, which):
    db = manifest(which)
    graph = checked_graph(work, db, which)
    out = work/'build'
    def obj(name):
        return out/path(name).with_suffix('.olean')
    for name, deps in graph.items():
        files = [work/'src'/path(name)] + [obj(n) for n in deps]
        verify(obj(name).is_file() and
               all(obj(name).stat().st_mtime_ns >= f.stat().st_mtime_ns for f in files),
               'Stale or missing module '+name)
    return db


def lean_data_path(work):
    """Retain all Lean kernel objects. Skip optional interpreter data for math proofs."""
    lib = (ROOT/'.lake/packages/mathlib/.lake/build/lib/lean').resolve()
    verify((lib/'Mathlib').is_dir(),'Build the main library first')
    out = work/'kernel-objects'
    for f in (lib/'Mathlib').rglob('*'):
        if not f.is_file():
            continue
        rel = f.relative_to(lib)
        needed = f.name.endswith(('.olean','.olean.private','.olean.server'))
        tactic = rel.parts[1] in ('Lean','Tactic','Util') and f.name.endswith(('.ir','.ir.sig'))
        if not (needed or tactic):
            continue
        dst = out/rel
        if dst.exists() or dst.is_symlink():
            verify(dst.resolve()==f.resolve(),'Unexpected link in '+str(out))
        else:
            dst.parent.mkdir(parents=True,exist_ok=True)
            dst.symlink_to(f)
    for f in lib.glob('Mathlib.olean*'):
        if f.name.endswith(('.olean','.olean.private','.olean.server')):
            dst = out/f.name
            if dst.exists() or dst.is_symlink():
                verify(dst.resolve()==f.resolve(),'Unexpected Mathlib root')
            else:
                dst.symlink_to(f)
    return out


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,default=GRH)
    cli.add_argument('--src',type=Path,help='Optional binary-goldbach-chowla checkout')
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--weak',action='store_true',help='Include the simultaneous inverse theorem and the corrected Elliott conjecture')
    cli.add_argument('--arrays',action='store_true',help='Also discharge the hypothesis of Proposition 2.1')
    cli.add_argument('--prepare-only',action='store_true')
    args = cli.parse_args()
    verify(args.jobs>=1,'Need at least one worker')
    work = args.work.resolve()
    work.mkdir(exist_ok=True,parents=True)
    db = manifest('grh')
    regenerate(work,source(work,args.src,'grh'),db)
    graph = checked_graph(work,db,'grh')
    if args.prepare_only:
        return
    build(work,graph,args.jobs,'grh')
    check_objects(work,'grh')
    env = os.environ.copy()
    env['LEAN_PATH'] = str(work/'build')+os.pathsep+env.get('LEAN_PATH','')
    if args.weak:
        args.arrays = True
    stem = 'WeakInverse' if args.weak else ('OneArray' if args.arrays else 'PrimeSums')
    if args.arrays:
        env['LEAN_PATH'] = str(lean_data_path(work))+os.pathsep+env['LEAN_PATH']
    proof = work/('Unconditional'+stem+'.lean')
    proof.write_bytes((HERE/(stem+'.lean.in')).read_bytes())
    try:
        output = subprocess.check_output(['lean','-j1','--trust=0','--tstack=400000',str(proof)],
                                         env=env,cwd=ROOT,text=True)
    except subprocess.CalledProcessError as exc:
        print(exc.output, flush=True)
        raise
    declarations = ['AffineElliott.nonvanishing','AffineElliott.prime_sums_unconditional']
    if args.arrays:
        declarations.append('AffineElliott.one_array_unconditional')
    if args.weak:
        declarations.append('AffineElliott.weak_phase_inverse_unconditional')
        declarations.append('AffineElliott.subtraction_estimate_unconditional')
        declarations.append('AffineElliott.phase_replacement_uniform_unconditional')
        declarations.append('AffineElliott.conductor_bound_unconditional')
        declarations.append('AffineElliott.all_conductors_unconditional')
        declarations.append('AffineElliott.model_corrections_unconditional')
        declarations.append('AffineElliott.large_model_unconditional')
        declarations.append('AffineElliott.phase_formula_unconditional')
        declarations.append('AffineElliott.phase_inverse_unconditional')
        declarations.append('AffineElliott.inverse_at_unconditional')
        declarations.append('AffineElliott.simultaneous_inverse_unconditional')
        declarations.append('AffineElliott.varying_functions_unconditional')
        declarations.append('AffineElliott.elliott_ordinary_unconditional')
        declarations.append('AffineElliott.elliott_log_unconditional')
        declarations.append('AffineElliott.missing_candidate_unconditional')
        declarations.append('AffineElliott.general_replacement_unconditional')
        declarations.append('AffineElliott.cell_formula_unconditional')
        declarations.append('AffineElliott.asymptotic_formula_unconditional')
        declarations.append('AffineElliott.standard_formula_unconditional')
        declarations.append('AffineElliott.liouville_distance_unconditional')
        declarations.append('AffineElliott.liouville_strong_unconditional')
        declarations.append('AffineElliott.slow_progression_unconditional')
        declarations.append('AffineElliott.separate_observations_unconditional')
        declarations.append('AffineElliott.poisson_dirichlet_residue_unconditional')
        declarations.append('AffineElliott.poisson_dirichlet_unconditional')
        declarations.append('AffineElliott.selection_density_unconditional')
        declarations.append('AffineElliott.four_signs_unconditional')
        declarations.append('AffineElliott.four_square_root_unconditional')
        declarations.append('AffineElliott.four_prefix_unconditional')
        declarations.append('AffineElliott.four_harmonic_unconditional')
        declarations.append('AffineElliott.prime_ordering_unconditional')
        declarations.append('AffineElliott.prime_cdf_unconditional')
        declarations.append('AffineElliott.local_elliott_unconditional')
        declarations.append('AffineElliott.local_observations_unconditional')
        declarations.append('AffineElliott.local_replacement_unconditional')
        declarations.append('AffineElliott.local_periodic_reduction_unconditional')
        declarations.append('AffineElliott.local_inverse_unconditional')
        declarations.append('AffineElliott.global_model_unconditional')
        declarations.append('AffineElliott.gowers_inverse_unconditional')
        declarations.append('AffineElliott.polynomial_inverse_unconditional')
        declarations.append('AffineElliott.profile_supplied_unconditional')
        declarations.append('AffineElliott.profile_limit_unconditional')
        declarations.append('AffineElliott.global_sharp_unconditional')
        declarations.append('AffineElliott.local_sharp_unconditional')
        declarations.append('AffineElliott.polynomial_supplied_unconditional')
        declarations.append('AffineElliott.polynomial_profile_unconditional')
        declarations.append('AffineElliott.local_neighbors_unconditional')
        declarations.append('AffineElliott.fixed_neighbors_unconditional')
        declarations.append('AffineElliott.fast_capture_unconditional')
        declarations.append('AffineElliott.free_inverse_unconditional')
        declarations.append('AffineElliott.free_replacement_unconditional')
        declarations.append('AffineElliott.free_formula_unconditional')
        declarations.append('AffineElliott.free_gowers_unconditional')
        declarations.append('AffineElliott.free_polynomial_unconditional')
        declarations.append('AffineElliott.class_inverse_unconditional')
        declarations.append('AffineElliott.class_replacement_unconditional')
        declarations.append('AffineElliott.multi_observation_unconditional')
        declarations.append('AffineElliott.multi_formula_unconditional')
        declarations.append('AffineElliott.multi_inverse_unconditional')
        declarations.append('AffineElliott.local_array_unconditional')
        declarations.append('AffineElliott.exterior_means_unconditional')
        declarations.append('AffineElliott.recovery_unconditional')
        declarations.append('AffineElliott.marked_law_unconditional')
        declarations.append('AffineElliott.terminal_dyad_unconditional')
        declarations.append('AffineElliott.archimedean_power_unconditional')
        declarations.append('AffineElliott.terminal_zero_unconditional')
        declarations.append('AffineElliott.twisted_power_unconditional')
        declarations.append('AffineElliott.terminal_polynomial_unconditional')
        declarations.append('AffineElliott.terminal_commutative_unconditional')
        declarations.append('AffineElliott.terminal_small_unconditional')
        declarations.append('AffineElliott.terminal_stretched_unconditional')
        declarations.append('AffineElliott.varying_cutoff_unconditional')
        declarations.append('AffineElliott.asymptotic_elliott_unconditional')
        declarations.append('AffineElliott.varying_primitive_unconditional')
        declarations.append('AffineElliott.kmt_elliott_unconditional')
        declarations.append('AffineElliott.corrected_elliott_unconditional')
    used = {}
    for decl in declarations:
        match = re.search("'"+re.escape(decl)+"' depends on axioms: "+r"\[([^\]]+)\]",output)
        verify(match is not None,'Incomplete axiom report: '+output)
        names = sorted(x.strip() for x in match.group(1).split(','))
        verify(set(names)<={'propext','Classical.choice','Quot.sound'},'Unexpected axiom')
        used[decl] = names
    report = {
        'lean':'v4.37.0-rc2', 'mathlib':MATHLIB,
        'repository':PINS['grh'][1], 'revision':PINS['grh'][2], 'modules':len(db),
        'manifest_sha256':digest((HERE/'grh.json').read_bytes()),
        'source_sha256':digest(proof.read_bytes()), 'axioms':used
    }
    output_file = 'verified-arrays.json' if args.arrays else 'verified.json'
    if args.weak:
        output_file = 'verified-weak.json'
    (work/output_file).write_text(json.dumps(report,indent=2)+'\n')
    print(output,end='')


if __name__ == '__main__':
    main()
