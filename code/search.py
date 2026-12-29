"""Continuous-price endpoint synthesis by lazy linear constraints.

With fixed rational a the objective is linear. Each partial tree is a NECESSARY
relaxation. A result is reported only when a reachable CLOSED machine exists at
that upper bound and passes the separate Fraction checker. Guards allow early
returns to canonical rows. They give the finite completion path in the paper.
"""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from fractions import Fraction as Q
from pathlib import Path
import time

import z3 as z

from certificate import Policy, link, require, save


class Unresolved(Exception):
    """A resource limit is not a mathematical answer."""


def R(q):
    return z.RealVal(str(q))


def frac(x):
    if z.is_int_value(x):
        return Q(x.as_long())
    if not z.is_rational_value(x):
        raise Unresolved(f'expected exact rational value, obtained {x}')
    return Q(x.numerator_as_long(), x.denominator_as_long())


def cap(B, a):
    """No-replenishment bound. Valid only as a necessary condition here."""
    a = Q(a)
    k = -(-B // a)
    return k*a/B * (1+a/B)**(B-k)


def label(key):
    n, word = key
    return f'{n}_{word}'


def child_of(key, up):
    k, w = key
    return (k, w + ('U' if up else 'D'))


def exact_rows(search, model, number=frac):
    def ev(e):
        return number(model.eval(e, model_completion=True))
    return {k:(n, ev(t), tuple(map(ev, p))) for k,(n,t,p) in search.rows.items()
            if z.is_true(model.eval(search.on[k], model_completion=True))}


def close_graph(B, a, D, rows, successors, allow=True):
    """BFS through any dominated represented row; never mix columns.

    For a non-rational ordered field, supply a callback implementing both
    successor maps and independently check the returned machine.
    """
    bucket = defaultdict(list)
    for key,(n,_,_) in rows.items():
        bucket[n].append(key)
    queue = deque([(B, '')])
    done, bad = {}, []
    while queue:
        key = queue.popleft()
        if key in done:
            continue
        n,t,x = rows[key]
        d = done[key] = dict(n=n,t=t,P=x)
        for step in (['up','down'] if n else ['up']):
            up = step == 'up'
            m = min(B,n+1) if up else n-1
            out = successors(x, step, t, a, B)
            for nxt in bucket[m]:
                if all(v<=y for v,y in zip(rows[nxt][2],out)):
                    queue.append(nxt)
                    d[step] = nxt
                    break
            else:
                bad.append(child_of(key, up))
    if bad:
        return None, bad
    idx = {k:i for i,k in enumerate(done)}
    for d in done.values():
        for step in ('up','down'):
            if step in d:
                d[step] = idx[d[step]]
    ans = dict(B=B, a=a, D=D, nodes=list(done.values()))
    if allow:
        Policy(ans)
    return ans, []


class Skeleton:
    """One state per canonical row, plus optional nodes below its refill.

    At every expanded position the constraints are necessary. At maximum
    depth every active boundary edge must be covered by its anchor. A disabled
    child leaves no constraints on its labels. Early returns are essential to
    the termination proof. The no-guard mode uses finite necessary relaxations
    too, but imposes no arbitrary deadline on the next return.
    """
    def __init__(self, B, A, D, system, guarded=True):
        require(type(B) is int and B>=1, 'bad capacity')
        self.B, self.A, self.D = B, A, D
        self.guarded = guarded
        self.depth = 4*B*B+B
        self.system = o = system
        self.r = r = [z.Real(f'cost_{i}') for i in range(B+1)]
        self.v = v = [D]+[z.Real(f'mark_{i}') for i in range(1,B+1)]
        self.rows, self.on, self.open = {}, {}, {}
        self.support = set()
        o.add(A>=1,D>=1,r[B]==0,r[0]>=B*D)
        for n in range(B+1):
            if n:
                o.add(v[n]>=1,v[n]<=v[n-1],r[n]>=0,
                      z.Or(z.And(v[n]==1,r[n]==z.If(r[n-1]<=A,R(0),r[n-1]-A)),
                           z.And(r[n]+A*v[n]==r[n-1],r[n]>=B*v[n])))
            U = tuple(z.If(r[n]>=(B-i)*v[n], r[n]-(B-i)*v[n], R(0))
                      for i in range(B+1))
            self.rows[n,''] = n,v[n],U
            self.on[n,''] = z.BoolVal(True)
            if n+1<B:
                self.open[n,'U'] = (n,'')
        # Canonical purchases always have a direct edge to the previous
        # anchor, as proved in Spine.lean. The other forced boundaries are
        # full stock (zero row) and empty stock (all differences equal D).

    def edge(self, par, up, x):
        B,A = self.B,self.A
        _,p,y = self.rows[par]
        if up:
            # All target rows are rising, so x[0] <= x[1] suffices at 0.
            return z.And([x[i+1]<=y[i] for i in range(B)])
        return z.And([x[i]<=y[i]+A*p for i in range(B+1)] +
                     [x[i-1]<=y[i]+(A-1)*p for i in range(1,B+1)])

    def covers(self, key, par, depth):
        """Additional sufficient closing constraint; never used to lower a bound."""
        up = key[1][-1]=='U'
        dest = self.rows[par][0] + (1 if up else -1)
        opts = [z.And(self.on[k], self.edge(par,up,x))
                for k,(n,_,x) in self.rows.items()
                if n==dest and (not k[1] or len(k[1])<depth)]
        return z.Implies(self.on[par],z.Or(opts))

    def expand(self, key):
        k,w = key
        par = self.open.pop(key)
        B,A,D,o,r = self.B,self.A,self.D,self.system,self.r
        n = self.rows[par][0]+(1 if w[-1]=='U' else -1)
        require(0<n<B, 'invalid expansion')
        self.support.add(key)
        if self.guarded and len(w)>self.depth:
            o.add(self.covers(key,par,0))
            return
        x = tuple(z.Real(f'p{label(key)}_{i}') for i in range(B+1))
        t = z.Real('t'+label(key))
        self.rows[key] = n,t,x
        live = self.on[key] = z.Bool('on'+label(key)) if self.guarded else z.BoolVal(True)
        rules = [1<=t, t<=D, x[0]>=0, self.edge(par,w[-1]=='U',x),
                 z.Or(t==1,z.And([x[i]+t<=x[i+1] for i in range(B)])),
                 x[B]+A*t>=r[n-1]]
        for i in range(B):
            rules.extend([x[i]<=x[i+1],x[i+1]<=x[i]+D])
        # Implications of taking zero or more fills from a viable row.
        rules.extend(x[B-j]>=r[n+j] for j in range(B-n+1))
        if self.guarded:
            o.add(z.Implies(live,self.on[par]),
                  z.Or(live,self.covers(key,par,0)),
                  z.Implies(live,z.And(rules)))
        else:
            o.add(rules)
        if n+1<B:
            self.open[k,w+'U'] = key
        if n>1:
            self.open[k,w+'D'] = key

    def closure_constraints(self, depth):
        return [self.covers(k,p,depth) for k,p in self.open.items()]

    def advance(self, bad):
        for key in sorted(set(bad)):
            require(key in self.open, f'missing mandatory edge {key}')
            self.expand(key)


class Frontier(Skeleton):
    def __init__(self,B,a,guarded=True):
        self.a = Q(a)
        require(self.a>=1,'bad target')
        self.start = time.perf_counter()
        self.opt = z.Optimize()
        super().__init__(B,R(self.a),z.Real('D'),self.opt,guarded)
        # D=a is feasible by the greedy policy and suffices for a lower cutoff.
        self.opt.add(self.D>=self.A, self.D<=R(cap(B,self.a)))
        self.goal = self.opt.maximize(self.D)

    def values(self, timeout):
        self.opt.set(timeout=timeout)
        status = self.opt.check()
        if status!=z.sat:
            raise Unresolved(f'optimisation {status}, {self.opt.reason_unknown()}')
        m = self.opt.model()
        D = frac(m.eval(self.D))
        if D!=frac(self.goal.upper()) or D!=frac(self.goal.lower()):
            raise Unresolved('uncertified objective value')
        return D,exact_rows(self,m)

    def close(self,D,rows):
        return close_graph(self.B,self.a,D,rows,link)

    def fit(self,D,depth,timeout):
        """Try a different optimal assignment with all boundary edges closed."""
        o = z.SolverFor('QF_LRA')
        o.set(timeout=timeout)
        o.add(self.opt.assertions())
        o.add(self.D==R(D))
        o.add(self.closure_constraints(depth))
        status = o.check()
        if status!=z.sat:
            return None
        ans,bad = self.close(D,exact_rows(self,o.model()))
        require(ans and not bad,'claimed closure failed the exact check')
        return ans

    def run(self, timeout=30000, limit=60, verbose=True, fit=True):
        it = 0
        while not limit or it<limit:
            D,rows = self.values(timeout)
            table,bad = self.close(D,rows)
            if verbose:
                print('round',it,'upper',D,'nodes',len(self.rows),'active',len(rows),
                      'missing',len(bad),'elapsed',round(time.perf_counter()-self.start,3),flush=True)
            if table is not None:
                return table
            if fit and it>=self.B:
                opts = [0,4] if it>=self.B+2 else [0]
                for depth in opts:
                    attempt = self.fit(D,depth,min(4000,timeout) if timeout else 4000)
                    if attempt is not None:
                        return attempt
            self.advance(bad)
            it += 1
        raise Unresolved('iteration limit, tree not closed')

    def verify_upper(self,D,timeout=30000):
        """Recheck the strict opposite in a feasibility solver."""
        o = z.SolverFor('QF_LRA')
        o.set(timeout=timeout)
        o.add(self.opt.assertions())
        o.add(self.D>R(D))
        if o.check()!=z.unsat:
            raise Unresolved('strict upper-bound test inconclusive')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('B',type=int)
    p.add_argument('a',type=Q)
    p.add_argument('--timeout',type=int,default=30000,help='per main SMT call in ms, 0 disables')
    p.add_argument('--limit',type=int,default=60,help='iteration limit, 0 disables')
    p.add_argument('--plain',action='store_true',help='heuristic unguarded expansion, without finite depth cutoff')
    p.add_argument('--no-fit',action='store_true')
    p.add_argument('--output',type=Path)
    args = p.parse_args()
    require(args.timeout>=0 and args.limit>=0,'invalid limit')
    search = Frontier(args.B,args.a,not args.plain)
    try:
        ans = search.run(args.timeout,args.limit,fit=not args.no_fit)
        search.verify_upper(ans['D'],args.timeout)
    except Unresolved as exc:
        p.exit(2,f'UNKNOWN: {exc}\n')
    print('CLOSED',args.B,args.a,ans['D'],len(ans['nodes']),'upper UNSAT, lower PASS')
    if args.output:
        save(args.output,ans)

if __name__=='__main__':
    main()
