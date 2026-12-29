"""Perform a clean, strict Lean build, dependency audit and kernel replay.

Run via "lake env python3 -B ../code/verify_lean.py" from lean/, or supply an
existing mathlib LEAN_PATH and put the pinned Lean distribution on PATH.
No packages are fetched by this script. No old Admission oleans are used.
"""
from pathlib import Path
from collections import Counter
import argparse
import hashlib
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
src = root/'lean'


def require(b, msg):
    if not b:
        raise ValueError(msg)


def modules():
    files = [src/'Admission.lean', *sorted((src/'Admission').glob('*.lean'))]
    byname = {'.'.join(p.relative_to(src).with_suffix('').parts):p for p in files}
    order = []
    parents = set()

    def visit(n):
        require(n not in parents, 'cyclic imports')
        if n in order:
            return
        parents.add(n)
        text = byname[n].read_text()
        forbidden = r'\b(sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by|extern|elab|run_cmd|macro)\b'
        require(not re.search(forbidden, text), 'unexpected proof feature in '+n)
        for dep in re.findall(r'^import\s+(\S+)', text, re.M):
            if dep.startswith('Admission.'):
                visit(dep)
            else:
                require(dep.startswith('Mathlib.'), 'unexpected import '+dep)
        order.append(n)
        parents.remove(n)

    visit('Admission')
    require(set(order)==set(byname), 'detached module(s)')
    return [(name,byname[name]) for name in order]


def run(args):
    require(args.jobs >= 1 and not (args.compile_only and args.fresh), 'incompatible options')
    files = modules()
    tmp = root/'tmp'
    tmp.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='isolated-',dir=tmp) as build:
        env = dict(os.environ)
        fresh = Path(build)
        (fresh/'Admission').mkdir()
        deps = []
        for entry in env.get('LEAN_PATH','').split(os.pathsep):
            if not entry:
                continue
            path = Path(entry).resolve()
            if path.is_dir() and not (path/'Admission').exists() and not (path/'Admission.olean').exists():
                deps.append(str(path))
        require(any((Path(p)/'Mathlib').is_dir() for p in deps), 'provide mathlib via lake env or LEAN_PATH')
        env['LEAN_PATH'] = os.pathsep.join([str(fresh),*deps])
        env['LEAN_NUM_THREADS'] = str(args.jobs)
        def check(*cmd):
            p = subprocess.run(cmd,env=env,cwd=src,text=True,capture_output=True)
            if p.returncode:
                raise SystemExit(' '.join(cmd)+'\n'+p.stdout+p.stderr)
            return p.stdout+p.stderr
        version = check('lean','--version').strip()
        require(('version '+(src/'lean-toolchain').read_text().strip().split(':v')[-1]+',') in version,
                'toolchain differs from lean-toolchain')
        print(version)
        for n,p in files:
            out = fresh/p.relative_to(src).with_suffix('.olean')
            msg = check('lean','-j',str(args.jobs),'-DwarningAsError=true','-o',str(out),str(p.relative_to(src)))
            require(not msg.strip(), n+': '+msg)
            print(n,hashlib.sha256(p.read_bytes()).hexdigest(),flush=True)
        print('STRICT BUILD',len(files),'modules,',sum(len(p.read_text().splitlines()) for _,p in files),'lines')
        audit = check('lean','-j',str(args.jobs),'-DwarningAsError=true','Audit.lean')
        decls = re.findall(r'^DECL (.+?) #\[(.*?)\]$',audit,re.M)
        n = int(re.search(r'^TOTAL (\d+)$',audit,re.M).group(1))
        require(n>0 and len(decls)==n, 'declaration count')
        expected = {k for k,_ in files}
        def entries(log):
            block = {}
            for line in log.splitlines():
                if line.startswith('MODULE '):
                    module = line[7:]
                    require(module not in block, 'repeated module')
                    block[module] = []
                if line.startswith('DECL '):
                    block[module].append(line)
            return block
        records = entries(audit)
        require(set(records)==expected,'module coverage')
        multiplicity = Counter(name for name, _ in decls)
        shared = sorted(name for name, count in multiplicity.items() if count > 1)
        # Identical equation lemma names can be generated independently in
        # sibling modules. Check those modules in separate import environments.
        probe_src = (src/'Audit.lean').read_text().split('open Admission Admission.Game')[0]
        for module, lines in sorted(records.items()):
            names = [line.split(' #[')[0][5:] for line in lines]
            require(len(names)==len(set(names)), 'duplicate within '+module)
            overlap = sorted(set(shared).intersection(names))
            if overlap:
                probe = fresh/'Probe.lean'
                probe.write_text(probe_src.replace('import Admission\n','import '+module+'\n',1))
                alone = check('lean','-j',str(args.jobs),'-DwarningAsError=true',str(probe))
                require(entries(alone)[module] == lines, 'separate axiom audit '+module)
                print('SEPARATE',module,*overlap)
        keys = Counter()
        for name,ax in decls:
            used = set(ax.split(', ')) if ax else set()
            require(used <= {'propext','Classical.choice','Quot.sound'},'unexpected dependency '+name)
            keys.update(used)
        if args.audit:
            args.audit.write_text(audit)
        print('AXIOMS',len(decls),'module entries,',len(multiplicity),'distinct names',sorted(keys.items()))
        print(audit.split(f'TOTAL {n}\n',1)[1].strip())
        if not args.compile_only:
            replay = check('leanchecker','-v','Admission')
            names = re.findall(r'^replaying (.+)$',replay,re.M)
            require(len(names)==len(expected) and set(names)==expected,'kernel replay coverage')
            print('REPLAY',len(names),*sorted(names))
            if args.fresh:
                replay = check('leanchecker','-v','--fresh','Admission')
                require('replaying Admission with --fresh' in replay, 'fresh replay')
                print('FRESH Admission with imported constants PASS')
        print('PASS')


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--audit',type=Path)
    p.add_argument('--compile-only',action='store_true')
    p.add_argument('--fresh',action='store_true',help='also replay the import closure in an empty environment')
    p.add_argument('-j','--jobs',type=int,default=2)
    run(p.parse_args())
