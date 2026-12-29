"""Reproduce the 22-state witness search for capacity and factor five.

This is a sufficient template, deliberately restricted by the tight chains
in the proof. UNSAT on this template would not imply a state lower bound.
All unknowns here are integer multiples of 1/70577.
"""
import argparse
from fractions import Fraction as Q
from pathlib import Path

import z3 as z

from certificate import Policy, link, save, require
from search import close_graph, frac, Unresolved

B, U, L = 5, 1046900, 70577
COUNTS = [1, 5, 9, 5, 1, 1]   # indexed by stock
COSTS = [5537580, L*40, L*20, L*10, L*5, 0]
SPINE = [U, L*100//13, L*4, L*2, L, L]
FIXED = {1: [SPINE[1], 209380, 325060, 412980, 482420],
         2: [SPINE[2], L*20//13, 93700, 121460, 139940, 148900],
         3: [SPINE[3], L]}


def construct(timeout):
    s = z.SolverFor('QF_LIA')
    s.set(timeout=timeout)
    states = [(b,k) for b in range(B,-1,-1) for k in range(COUNTS[b])]
    price = {u:z.Int('t%d_%d'%u) for u in states}
    row = {u:[z.Int('v%d_%d_%d'%(*u,x)) for x in range(6)] for u in states}

    def edge(u,v):
        if u[0]<v[0]:
            return z.And([row[v][x+1]<=row[u][x] for x in range(5)])
        return z.And([row[v][x]<=row[u][x]+5*price[u] for x in range(6)] +
                     [row[v][x]<=row[u][x+1]+4*price[u] for x in range(5)])

    for b,k in states:
        u = b,k
        t,p = price[u],row[u]
        # Do not pin stock four to its canonical row. A common row at
        # threshold one is needed by multiple incoming refill edges.
        if not k and b!=4:
            s.add(t==SPINE[b])
            s.add([p[r]==max(0,COSTS[b]-(5-r)*SPINE[b]) for r in range(6)])
        else:
            s.add(t>=L,t<=U,p[0]>=0,p[5]+5*t>=COSTS[b-1],
                  z.Or(t==L,z.And([p[r]+t<=p[r+1] for r in range(5)])))
            for r in range(5):
                s.add(p[r]<=p[r+1],p[r+1]<=p[r]+U)
            for r in range(6-b):
                s.add(p[5-r]>=COSTS[b+r])
            if b==4:
                s.add(t==L)
            elif k<len(FIXED[b]):
                s.add(t==FIXED[b][k])
            elif k>len(FIXED[b]):
                s.add(p[5]>=row[b,k-1][5])
        if b>0:
            if not k or b==1 or (b==2 and k==1):
                s.add(edge(u,(b-1,0)))
            elif b==2 and k<6:
                s.add(edge(u,(b-1,k if k<5 else 0)))
            else:
                s.add(z.Or([edge(u,(b-1,j)) for j in range(COUNTS[b-1])]))
        if b<5:
            if b<2:
                s.add(edge(u,(b+1,k+1)))
            elif u==(2,0):
                s.add(edge(u,(3,1)))
            else:
                s.add(z.Or([edge(u,(b+1,j)) for j in range(COUNTS[b+1])]))
    status = s.check()
    if status!=z.sat:
        raise Unresolved(f'restricted template returned {status}')
    m = s.model()
    values = {u:(u[0],frac(m.eval(price[u]))/L,tuple(frac(m.eval(t))/L for t in row[u]))
              for u in states}
    values[B,''] = values.pop((B,0))
    result,bad = close_graph(B,Q(5),Q(U,L),values,link)
    require(not bad and result is not None,'unclosed output')
    Policy(result)
    return result


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timeout',type=int,default=30000)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    require(args.timeout>=0,'bad timeout')
    try:
        table = construct(args.timeout)
    except Unresolved as error:
        parser.exit(2,f'UNKNOWN: {error}\n')
    print('CLOSED',B,5,table['D'],len(table['nodes']),'table PASS')
    if args.output:
        save(args.output,table)
