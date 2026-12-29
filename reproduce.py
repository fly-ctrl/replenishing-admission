"""Offline checks in a clean temporary directory. The default needs Python alone."""
import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'SHA256SUMS'


def check(value, why):
    if not value:
        raise ValueError(why)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    files = []
    for line in MANIFEST.read_text(encoding='ascii').splitlines():
        match = re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9_./-]+)', line)
        check(match, 'malformed manifest line')
        expected, name = match.groups()
        rel = PurePosixPath(name)
        check(not rel.is_absolute() and '..' not in rel.parts and rel.as_posix() == name,
              'invalid path in manifest')
        path = ROOT / rel
        check(path.resolve(strict=True) == path and path.is_file(), 'not a regular file: '+name)
        check(digest(path) == expected, 'digest mismatch: '+name)
        files.append(name)
    check(files == sorted(set(files)) and len({s.casefold() for s in files}) == len(files),
          'unsorted or overlapping manifest')
    check({'reproduce.py', 'lean/Admission.lean', 'paper/admission.tex',
           'output/pdf/admission.pdf', 'data/b4-D6.json', 'data/b5-a5.json'} <= set(files),
          'incomplete source manifest')
    print('SHA256SUMS', digest(MANIFEST), len(files), 'files PASS', flush=True)
    return files


def interpreter(exe):
    # Preserve a virtual environment's python symlink.
    loc = shutil.which(exe)
    check(loc, 'interpreter not found: '+exe)
    return os.path.abspath(loc)


def reproduce(args):
    start = digest(MANIFEST)
    files = inventory()
    if args.integrity:
        return
    with tempfile.TemporaryDirectory(prefix='admission-') as tmp:
        work = Path(tmp).resolve()
        source = work/'source'
        for name in files:
            if name == 'output/pdf/admission.pdf':
                continue
            dst = source/name
            dst.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT/name, dst)
        scratch = source/'tmp'
        scratch.mkdir()
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONNOUSERSITE='1',
                   PYTHONUTF8='1', TMPDIR=str(scratch))
        for key in ('PYTHONPATH','PYTHONHOME','TEXINPUTS','BIBINPUTS','TEXMFOUTPUT'):
            env.pop(key, None)
        if 'LEAN_PATH' in env:
            env['LEAN_PATH'] = os.pathsep.join(
                str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p)

        def run(*cmd, python=sys.executable, base=source, code=0, markers=()):
            print('>', *cmd, flush=True)
            proc = subprocess.run([python, '-B', *cmd], cwd=base, env=env, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(proc.stdout, end='', flush=True)
            check(proc.returncode == code, f'{cmd[0]} exited {proc.returncode}, expected {code}')
            for marker in markers:
                check(marker in proc.stdout, f'{cmd[0]} missing {marker!r}')

        def same(out, reference):
            check((source/out).read_bytes() == (source/reference).read_bytes(),
                  'byte mismatch: '+reference)
            print('Byte match', reference, flush=True)

        tables = [s for s in files if s.startswith('data/') and s.endswith('.json')]
        check(len(tables) == 7, 'expected seven tables')
        run('code/certificate.py', *tables)
        run('code/validate.py', markers=('enumerated_prefixes 27342','physical_vertices 318',
                                        'rejected_controls 34','PASS'))
        run('code/reverse.py', *tables)
        run('code/check_player.py')
        run('code/proof_tables.py', markers=('four tests 378 tight 132','five tests 735 tight 221'))
        run('code/proof_arithmetic.py')
        run('code/adversary.py', '--output', 'tmp/trial.json')
        run('code/adversary.py', '--check', 'trials/b2-D6.json')
        same('tmp/trial.json','trials/b2-D6.json')
        run('code/emit.py', 'data/b5-a5.json', 'fiveTable', 'tmp/FiveTable.lean')
        run('code/emit_quintic.py', 'data/b4-D6.json', 'tmp/QuinticTable.lean')
        for n in ('FiveTable.lean','QuinticTable.lean'):
            same('tmp/'+n, 'lean/Admission/'+n)

        if args.all or args.solvers:
            solver = interpreter(args.solver_python)
            # Give the generator only the public programs, no input tables.
            fresh = work/'generator'
            shutil.copytree(source/'code', fresh/'code')
            run('code/regenerate.py','--output','data','--no-compare',python=solver,base=fresh)
            check(sorted(p.name for p in (fresh/'data').iterdir()) ==
                  sorted(Path(s).name for s in tables), 'wrong output list')
            for name in tables:
                check((fresh/name).read_bytes() == (source/name).read_bytes(),
                      'different generated certificate: '+name)
            print('All seven certificates reproduced byte for byte', flush=True)
            run('code/derive.py', python=solver)
            run('code/replay_bases.py', python=solver, markers=('PASS',))
            run('code/basis.py','factor','2','5','--limit','1',
                python=solver, code=2, markers=('UNKNOWN',))
            run('code/search.py','5','5','--output','tmp/five.json',
                python=solver,markers=('1046900/70577','upper UNSAT, lower PASS'))
            run('code/factor.py','4','6','--recheck','data/b4-D6.json',
                python=solver, markers=('strict UNSAT, table PASS',))
            run('code/experiments.py', python=solver,
                markers=('forward matches 33','inverse matches 8','direct algebraic table','PASS'))

        if args.all or args.paper or args.identical_pdf:
            run('paper/build.py')
            run('paper/preflight.py',python=interpreter(args.pdf_python))
            pdf = 'output/pdf/admission.pdf'
            match = digest(source/pdf) == digest(ROOT/pdf)
            print('PDF byte match', match, flush=True)
            if args.identical_pdf:
                check(match, 'different PDF bytes, check the TeX distribution and fonts')

        if args.all or args.lean:
            run('code/verify_lean.py','--audit','tmp/axioms.txt','--fresh','-j',str(args.jobs),
                markers=('STRICT BUILD 58 modules','REPLAY 58 ','FRESH Admission','PASS'))
            print('Declaration audit SHA-256', digest(scratch/'axioms.txt'), flush=True)
        for name in files:
            if name != 'output/pdf/admission.pdf':
                check(digest(source/name) == digest(ROOT/name), 'changed input: '+name)
    check(start == digest(MANIFEST) and files == inventory(), 'source manifest changed')
    print('Requested checks PASS')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--integrity',action='store_true',help='only check the source manifest')
    ap.add_argument('--all',action='store_true',help='include solvers, Lean and the paper')
    ap.add_argument('--solvers',action='store_true',help='include regeneration, basis and solver checks')
    ap.add_argument('--lean',action='store_true',help='include strict rebuild, axiom audit and both replays')
    ap.add_argument('--paper',action='store_true',help='include typesetting and PDF inspection')
    ap.add_argument('--identical-pdf',action='store_true',help='also require identical rebuilt PDF bytes')
    ap.add_argument('--solver-python',default=sys.executable,help='interpreter with requirements.txt')
    ap.add_argument('--pdf-python',default=sys.executable,help='interpreter with paper/requirements.txt')
    ap.add_argument('-j','--jobs',type=int,default=2,help='Lean threads')
    opts = ap.parse_args()
    if opts.integrity and any((opts.all,opts.solvers,opts.lean,opts.paper,opts.identical_pdf)):
        ap.error('--integrity is a stand-alone option')
    reproduce(opts)
