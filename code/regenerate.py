"""Regenerate all seven certificate files without reading them as inputs.

Run with the pinned solver environment. The two small capacity-four controls
use explicit policy templates. The quintic display has two simplified entries.
Other solver versions can select different feasible vertices or labelings.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import subprocess
import sys
import tempfile

from certificate import Policy, read, require, save
from reverse import verify

HOME = Path(__file__).resolve().parents[1]
FILES = ('b2-D5','b3-D3','b3-D5','b4-D6','b4-a3over2','b4-a4','b5-a5')


def greedy():
    a = Q(3,2)
    nodes = []
    for n in range(4,-1,-1):
        node = dict(n=n, t='1' if n else str(a), up=max(3-n,0),
                    P=[str(a*max(0,x-n)) for x in range(5)])
        if n:
            node['down'] = 5-n
        nodes.append(node)
    return dict(B=4, a=str(a), D=str(a), nodes=nodes)


def earlier_four():
    """Earlier project controller for factor 4, in units of 1/63."""
    program = [(4,63,0,1), (3,63,0,2), (2,126,1,3), (1,252,4,5),
               (2,63,1,3), (0,464,6,None), (1,116,7,5), (2,63,1,8),
               (1,169,9,5), (2,74,1,10), (1,211,11,5), (2,75,1,3)]
    # Recover the continuation allowances over all comparator stocks.
    row = [[0]*5 for _ in program]
    for _ in range(5*len(program)):
        nxt = []
        for i,(n,t,up,down) in enumerate(program):
            r = []
            for x in range(5):
                v = max(0,row[up][min(4,x+1)])
                if n:
                    v = max(v,row[down][x]-4*t)
                    if x:
                        v = max(v,row[down][x-1]-3*t)
                if x and (not n or t>63):
                    v = max(v,row[i][x-1]+t)
                r.append(v)
            nxt.append(r)
        if row == nxt:
            break
        row = nxt
    else:
        raise ArithmeticError('continuation values did not stabilize')
    # Choose the same three slack coordinates as in the distributed control.
    row[6][0] = row[6][1]-program[6][1]
    row[7][1] = row[6][0]
    row[9][2] = row[8][1]
    nodes = []
    for r,(n,t,up,down) in zip(row,program,strict=True):
        node = dict(n=n,t=str(Q(t,63)),up=up,P=[str(Q(x,63)) for x in r])
        if n:
            node['down'] = down
        nodes.append(node)
    return dict(B=4,a='4',D=str(Q(464,63)),nodes=nodes)


def table4(raw):
    """Rewrite two proof-only coordinates. The decisions remain unchanged."""
    p = Policy(raw)
    require(p.B==4 and p.D==6 and len(p.values)==14 and
            p.number.p==(-1392,-1056,-52,65,13,1),'different quintic representation')
    require(p.values[3][0]==3 and p.values[3][1]==1, 'different labeling')
    raw['nodes'][3]['P'][2:4] = [['-1/2','1/2'],['-1','1']]
    Policy(raw)
    return raw


def rebuild(folder):
    def run(script, *args):
        path = folder/'generated.json'
        subprocess.run([sys.executable,'-B',str(HOME/'code'/script),
                        *map(str,args),'--output',str(path)],cwd=HOME,check=True)
        data = read(path)
        path.unlink()
        return data

    for key in FILES:
        if '-D' in key:
            data = run('factor.py', int(key[1]), int(key[-1]))
            if key == 'b4-D6':
                data = table4(data)
            data.pop('derivation', None)
        elif key == 'b4-a3over2':
            data = greedy()
        elif key == 'b4-a4':
            data = earlier_four()
        else:
            data = run('compact.py')
        p = Policy(data)
        states, count, _ = verify(data)
        require(states == len(p.values),'graph mismatch')
        save(folder/(key+'.json'), data)
        print('generated', key, states, 'states', count, 'pairs',flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,help='keep outputs in a new directory')
    parser.add_argument('--no-compare',action='store_true',help='reconstruct without opening data/')
    args = parser.parse_args()
    (HOME/'tmp').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HOME/'tmp') as scratch:
        dst = args.output.resolve() if args.output else Path(scratch)
        if args.output:
            dst.mkdir(parents=True,exist_ok=False)
        rebuild(dst)
        if not args.no_compare:
            for key in FILES:
                name = key+'.json'
                require((dst/name).read_bytes()==(HOME/'data'/name).read_bytes(),
                        'different witness: '+name)
            print('seven certificates byte-identical PASS')
        else:
            print('seven regenerated certificates validated PASS')


if __name__=='__main__':
    main()
