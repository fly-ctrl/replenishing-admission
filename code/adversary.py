"""Find a finite rational, adaptive obstruction on a prescribed menu.

The search uses forward maximum rewards at each exact offline balance.
The checker uses literal offline take/leave enumeration on completed
branches. A failed finite search is not evidence of feasibility over reals.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import lcm
from pathlib import Path

from certificate import read, require, save, rat


def find(B, a, D, prices, horizon, units):
    require(B>0 and 1<=a and D>=1 and horizon>=0 and units>=0,'game or limits')
    require(all(1<=p<=D for p in prices),'menu')
    scale = lcm(*(p.denominator for p in prices))
    menu = [(int(p*scale)*a.denominator,int(p*scale)*a.numerator,str(p)) for p in prices]

    def best(x,y):
        if x is None: return y
        if y is None: return x
        return max(x,y)

    @lru_cache(None)
    def lose(k,m,n,row):
        if any(x is not None and x>0 for x in row):
            return 'stop'
        if k==0:
            return None
        if m:
            up = (None,)+row[:B-1]+(best(row[B-1],row[B]),)
            attack = lose(k-1,m-1,min(n+1,B),up)
            if attack:
                return dict(fill=attack)
        for val,debit,price in menu:
            nxt = tuple(best(row[i],None if x is None else x+val)
                        for i,x in enumerate(row[1:])) + (row[B],)
            no = lose(k-1,m,n,nxt)
            if no is None:
                continue
            t = dict(bid=price,reject=no)
            if n:
                yes = lose(k-1,m,n-1,tuple(None if x is None else x-debit for x in nxt))
                if yes is None:
                    continue
                t['accept'] = yes
            return t
        return None

    for length in range(horizon+1):
        tree = lose(length,units,B,(None,)*B+(0,))
        if tree:
            return dict(B=B,D=str(D),a=str(a),units=units,tree=tree)
    return None


def physical(B,stream):
    """Enumerate all comparator decisions, without a dynamic program."""
    best = Q(0)
    for bits in product((False,True),repeat=sum(p is not None for p in stream)):
        n,g,it = B,Q(0),iter(bits)
        for p in stream:
            if p is None:
                n = min(B,n+1)
            elif next(it):
                if not n:
                    break
                g += p
                n -= 1
        else:
            best = max(g,best)
    return best


def verify(cert):
    B,a,D,M = cert['B'],rat(cert['a']),rat(cert['D']),cert['units']
    require(type(B) is type(M) is int and B>=1 and M>=0 and a>=1 and D>=1,'parameters')
    count = Counter()
    gaps = []

    def visit(t,n,spent,on,stream):
        count['nodes'] += 1
        if t=='stop':
            gap = physical(B,stream)-a*on
            require(gap>0,'leaf does not win strictly')
            gaps.append(gap)
            count['depth'] = max(count['depth'],len(stream))
            count['max_units'] = max(count['max_units'],spent)
            count['leaves'] += 1
        elif set(t)=={'fill'}:
            require(spent<M,'refill budget')
            visit(t['fill'],min(n+1,B),spent+1,on,stream+[None])
        else:
            require(set(t)==({'bid','reject','accept'} if n else {'bid','reject'}),'response set')
            p = rat(t['bid'])
            require(1<=p<=D,'out-of-range price')
            visit(t['reject'],n,spent,on,stream+[p])
            if n:
                visit(t['accept'],n-1,spent,on+p,stream+[p])
    visit(cert['tree'],B,0,Q(0),[])
    return dict(count,min_gap=str(min(gaps)))


def demo():
    return find(2,Q(4),Q(6),list(map(Q,['1','17/8','5/4','6'])),8,1)


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--check',type=Path)
    p.add_argument('--output',type=Path)
    args = p.parse_args()
    cert = read(args.check) if args.check else demo()
    if cert is None:
        p.exit(2,'UNKNOWN: no tree within the limits\n')
    print('ADVERSARY',cert['B'],cert['a'],cert['D'],verify(cert),'PASS')
    if args.output:
        save(args.output,cert)
