"""Regenerate small endpoints from an empty solver, with exact cross-checks.

The older two- and three-unit formulas are used only after each fresh solve.
The data files for inverse checks specify expected roots, never solver inputs
unless --recheck is requested. The table sizes are not minimality claims.
"""
import argparse
from fractions import Fraction as Q
from importlib.metadata import version
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory

from certificate import Policy, read, require
from validate import physical_graph, HOME


def small(B,a):
    """Regression values from earlier project work for capacities 1 to 3."""
    if B==1:
        return a
    if B==2:
        return max(a,a*a*(a+2)/(2*(2*a+1)))
    require(B==3,'small formula unavailable')
    if a<=3:
        return max(a,2*a*a*(a+3)/(3*(3*a+1)))
    if 4*a*a-15*a-9<=0:
        return a*a*(a+3)**2/(9*(3*a+1))
    if 5*a*a-12*a-45<=0:
        return a*(a*a+3*a+18)/27
    if 3*a**3-a*a-66*a-90<=0:
        return a*(a+3)*(a*a+4*a+9)/(9*(3*a+7))
    if a<=6:
        return a*a*(a+3)*(a*a+7*a+13)/(9*(a+1)*(3*a+10))
    if a*a-6*a-3<=0:
        return a*a*(4*a+15)/(3*(3*a+10))
    return a*a*(a+3)*(a**3+7*a*a+14*a+4)/(3*(a+1)*(3*a+1)*(3*a+10))


def forward(timeout):
    from search import Frontier
    cases = {1:'1 3/2 73/15 10000',
             2:'1 3/2 2 27/10 11/4 3 4 8 31/3',
             3:'1 3/2 2 9/4 5/2 3 13/4 7/2 4 13/3 9/2 5 11/2 6 25/4 7 10'}
    examples = [(B,a,small(B,a)) for B,line in cases.items() for a in map(Q,line.split())]
    examples += [(4,Q(3,2),Q(3,2)),(4,Q(4),Q(464,63)),(5,Q(5),Q(1046900,70577))]
    for B,a,ref in examples:
        search = Frontier(B,a)
        result = search.run(timeout,60,False)
        D = result['D']
        require(D==ref,'mismatch with exact reference')
        search.verify_upper(D,timeout)
        require(Policy(result).D==D,'bad table')
        v,e,k = physical_graph(result)
        print('frontier',B,a,D,'states',len(result['nodes']),'expanded',len(search.rows),
              'product',v,'strict UNSAT',flush=True)
    print('forward matches',len(examples))


def inverse(timeout,recheck):
    jobs = [(1,Q(1),None),(1,Q(23,7),None),(3,Q(1),None),(2,Q(3,2),None)]
    for path in sorted((HOME/'data').glob('*-D*.json')):
        d = read(path)
        jobs.append((d['B'],Q(d['D']),path))
    # A fresh process per game avoids carrying any solver state between games.
    with TemporaryDirectory(dir=HOME/'tmp') as place:
        for B,D,path in jobs:
            out = Path(place)/'result.json'
            args = [sys.executable,'-B','code/factor.py',str(B),str(D),
                    '--output',str(out),'--timeout',str(timeout)]
            if path and recheck:
                args += ['--recheck',str(path)]
            p = subprocess.run(args,cwd=HOME)
            require(p.returncode==0,'inverse solve incomplete')
            d = read(out)
            obj = Policy(d)
            require(obj.B==B and obj.D==D,'wrong inverse inputs')
            if path:
                target = read(path)['target']
                Policy(dict(d,target=target))
            else:
                require(obj.a==D,'trivial inverse')
            physical_graph(d)
    print('inverse matches',len(jobs))


def direct(timeout):
    """Exercise exact algebraic model extraction without interpolation."""
    from factor import attempt, rational
    target = read(HOME/'data/b2-D5.json')['target']
    ok,table,k = attempt(2,Q(5),target,False,timeout,5)
    require(ok and Policy(table).B==2,'direct path')
    physical_graph(table)
    # One false polynomial guess on each side. Do not promote a failed
    # sufficient closure to a lower bound.
    more,_,_ = attempt(2,Q(5),rational(Q(4)),True,timeout,6)
    less,_,_ = attempt(2,Q(5),rational(Q(3)),False,timeout,6)
    require(more and not less,'incorrect guess rejection')
    print('direct algebraic table, lower and higher controls PASS',k)


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--timeout',type=int,default=30000)
    p.add_argument('--recheck',action='store_true')
    p.add_argument('--only',choices=['forward','inverse','direct'])
    args = p.parse_args()
    require(args.timeout>=0,'bad timeout')
    (HOME/'tmp').mkdir(exist_ok=True)
    print('Python',platform.python_version(),'z3-solver',version('z3-solver'),
          'sympy',version('sympy'),'mpmath',version('mpmath'),flush=True)
    if not args.only or args.only=='forward':
        forward(args.timeout)
    if not args.only or args.only=='direct':
        direct(args.timeout)
    if not args.only or args.only=='inverse':
        inverse(args.timeout,args.recheck)
    print('PASS')
