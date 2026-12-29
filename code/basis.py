"""Literal finite synthesis by basis enumeration. SymPy, no SMT.

This implements the existence algorithm of Section 5.2. Its intended use is
tiny regressions and inspection. The guarded search is much faster. A partial
enumeration stops with UNKNOWN unless the universal elementary bound is met.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import argparse

import sympy as sy
from sympy.polys.matrices import DomainMatrix

from algebra import Element, Root, count, gcd
from certificate import Policy, read, require, save

HOME = Path(__file__).resolve().parents[1]
U = sy.Symbol('u')
RING = sy.QQ.poly_ring(U)


def topologies(B,m):
    """Relabel in descending stock order. Every stock occurs by offering D."""
    for extras in combinations_with_replacement(range(B+1),m-B-1):
        stock = sorted((*range(B+1),*extras),reverse=True)
        groups = [[i for i,n in enumerate(stock) if n==j] for j in range(B+1)]
        options = [list(product(groups[min(B,n+1)],groups[n-1] if n else [None]))
                   for n in stock]
        for edges in product(*options):
            reached = {0}
            todo = [0]
            while todo:
                for k in edges[todo.pop()]:
                    if k is not None and k not in reached:
                        reached.add(k)
                        todo.append(k)
            if len(reached)<m:
                continue
            # Initial threshold must be 1. A high mode also allows equality.
            for high in product(*[(False,True) if n and i else (False,)
                                  for i,n in enumerate(stock)]):
                yield [(n,*edges[i],high[i]) for i,n in enumerate(stock)]


def polynomial(p):
    return sy.Poly(p.as_expr(),U,domain=sy.QQ)


def encode(x):
    if isinstance(x,Element):
        return list(map(str,x.vec))
    return str(x)


def points(p):
    """All real roots, represented canonically by an irreducible factor."""
    if not p or p.degree()<=0:
        return
    for f,_ in polynomial(p).factor_list()[1]:
        if f.degree()==1:
            yield Q(-f.nth(0)/f.nth(1))
        else:
            k = f.clear_denoms(convert=True)[1].primitive()[1]
            if k.LC()<0:
                k = -k
            for (l,h),_ in k.intervals():
                yield dict(polynomial=list(map(int,k.all_coeffs()[::-1])),
                           interval=[str(l),str(h)])


def lower(x,y):
    """Compare isolated real algebraic numbers without floating approximations."""
    if x==y:
        return False
    if isinstance(x,Q) and isinstance(y,Q):
        return x<y
    if isinstance(y,Q):
        return Root(x).gen<y
    if isinstance(x,Q):
        return Root(y).gen>x
    a,b = Root(x),Root(y)
    # Equal roots need not have identical encoding. Prove equality first,
    # since interval refinement alone never separates equal irrational roots.
    l, r = max(a.l,b.l), min(a.r,b.r)
    if l < r:
        common = gcd(a.p,b.p)
        if len(common)>1 and count(common,l,r):
            return False
    while a.l<b.r and b.l<a.r:
        a.refine()
        b.refine()
    return a.r<=b.l


def evaluate(p,u):
    return sum((Q(int(v.numerator),int(v.denominator))*power(u,k)
                for (k,),v in p.to_dict().items()),Q(0))


def power(u,k):
    t = Q(1)
    for _ in range(k):
        t *= u
    return t


def matrix(M):
    return DomainMatrix.from_Matrix(M).convert_to(RING)


class System:
    """One topology and choice of low/high modes. Last column is added."""
    def __init__(self,B,fixed,direction,graph):
        self.B,self.graph,self.fixed,self.forward = B,graph,Q(fixed),direction=='span'
        a,D = (sy.Rational(fixed),U) if self.forward else (U,sy.Rational(fixed))
        m = len(graph)
        self.names = []
        def variable(i,j):
            self.names.append((i,j))
            return sy.Symbol('v'+str(len(self.names)))
        T = [variable(i,-1) if high else (1 if n else D)
             for i,(n,_,_,high) in enumerate(graph)]
        P = [[variable(i,j) if i else 0 for j in range(B+1)] for i in range(m)]
        slacks = [U-1]
        for i,(n,up,down,high) in enumerate(graph):
            p,t = P[i],T[i]
            slacks += [t-1,D-t,p[0]]
            for x in range(B+1):
                slacks.append(p[max(0,x-1)]-P[up][x])
                if x:
                    slacks.append(p[x]-p[x-1]-(t if high or not n else 0))
                if n:
                    slacks.append(p[x]+a*t-P[down][x])
                    if x:
                        slacks.append(p[x]+(a-1)*t-P[down][x-1])
        # Removing duplicate and identically zero rows leaves the same system.
        terms = [s for s in dict.fromkeys(map(sy.expand,slacks)) if s!=0]
        terms.sort(key=lambda s: not (s.free_symbols-{U}))
        self.n = len(self.names)
        symbols = sy.symbols(f'v1:{self.n+1}')
        A,b = sy.linear_eq_to_matrix(terms,symbols)
        self.M = matrix(A.row_join(-b))
        self.K = A.rows

    def bases(self):
        # When all offers are 1, the greedy certificate gives a useful
        # ordering. Also try its tight basis at other parameter values.
        # This changes no bounds. The full combinations iterator follows.
        guess = sy.Matrix([1 if j<0 else max(0,j-self.graph[i][0])
                           for i,j in self.names]+[1])
        numeric = self.M.to_Matrix().subs(U,1)
        live = [k for k,v in enumerate(numeric*guess) if v==0]
        pivots = numeric.extract(live,range(self.n)).T.rref()[1]
        start = tuple(live[i] for i in pivots)
        if len(start)==self.n:
            yield start
        for rows in combinations(range(self.K),self.n):
            if rows!=start:
                yield rows

    def border(self,rows,cols,free=None):
        """determinant, Cramer numerators and every bordered determinant."""
        j = self.n if free is None else free
        A = self.M.extract(rows,cols)
        c = self.M.extract(rows,[j])
        det = A.det()
        if not det:
            return None
        y,d = A.solve_den_rref(-c)
        # Preserve the actual rank-loss set if the library cancels factors.
        if d!=det:
            y = y.applyfunc(lambda v: (v*det).exquo(d))
            d = det
        require((A*y+c*d).is_zero_matrix,'fraction-free solution identity')
        indices = range(self.K)
        z = self.M.extract(indices,cols)*y+self.M.extract(indices,[j])*d
        return d,[v[0] for v in y.to_list()],[v[0] for v in z.to_list()]

    def table(self,point,d,num,slacks):
        field = Root(point) if isinstance(point,dict) else None
        u = field.gen if field else point
        det = evaluate(d,u)
        # A polynomial minor can vanish at a particular algebraic root.
        # Such a basis must be discarded before attempting field inversion.
        if det == 0 or any(evaluate(p,u)*det<0 for p in slacks):
            return None
        if field:
            mod = sy.Poly(list(reversed(point['polynomial'])),U,domain=sy.QQ)
            inv = sy.invert(polynomial(d),mod)
            coef = list(reversed(inv.all_coeffs()))
            inverse = field(list(map(str,coef)))
        else:
            inverse = Q(1)/det
        values = {name:evaluate(p,u)*inverse for name,p in zip(self.names,num,strict=True)}
        a,D = (self.fixed,u) if self.forward else (u,self.fixed)
        nodes = []
        for i,(n,up,down,high) in enumerate(self.graph):
            t = values[i,-1] if high else (1 if n else D)
            row = [encode(values[i,x] if i else 0) for x in range(self.B+1)]
            node = dict(n=n,t=encode(t),P=row,up=up)
            if n:
                node['down'] = down
            nodes.append(node)
        out = dict(B=self.B,D=encode(D),a=encode(a),nodes=nodes)
        if field:
            require(not self.forward,'unexpected irrational forward candidate')
            out.update(field=point,target=point)
        elif not self.forward:
            out['target'] = dict(rational=str(point))
        Policy(out)
        return out


def solve(B,fixed,direction,limit=500):
    """Enumerate weak inequality vertices. A zero limit removes the budget."""
    require(B>0 and fixed>=1 and direction in ('factor','span') and limit>=0,'bad input')
    forward = direction=='span'
    fixed = Q(fixed)
    k = -(-B//fixed)
    lo,hi = (fixed,k*fixed/B*(1+fixed/B)**(B-k)) if forward else (Q(1), fixed)
    # When B=1 the elementary no-supply obstruction also gives a >= D.
    if B==1 and not forward:
        lo = fixed
    N = (B+1)*2**(4*B*B+B+1)
    best,answer = None,None
    stats = Counter()
    if limit==0 and B>1:
        print('Unrestricted basis search can be prohibitive.',flush=True)
    for m in range(B+1,N+1):
        for graph in topologies(B,m):
            instance = System(B,fixed,direction,graph)
            stats['graphs_and_modes'] += 1
            for rows in instance.bases():
                if limit and stats['bases']>=limit:
                    return None,dict(stats)
                stats['bases'] += 1
                result = instance.border(rows,range(instance.n))
                if not result:
                    continue
                d,y,s = result
                stats['nonsingular_polynomial'] += 1
                require(all(not z or z.degree()<=m for z in [d,*s]),'degree bound')
                # A nonzero denominator persists locally. Thus an interior
                # optimum must make some nonconstant slack numerator vanish.
                cand = [hi,lo] if forward else [lo,hi]
                for r in s:
                    cand.extend(points(r))
                for x in cand:
                    if lower(x,lo) or lower(hi,x):
                        continue
                    if best is not None and not (lower(best,x) if forward else lower(x,best)):
                        continue
                    table = instance.table(x,d,y,s)
                    if table:
                        best,answer = x,table
                        if best==(hi if forward else lo):
                            stats['universal_bound_met'] = 1
                            return answer,dict(stats)
    require(answer,'greedy system missing')
    return answer,dict(stats)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('direction',choices=['span','factor'])
    parser.add_argument('B',type=int)
    parser.add_argument('fixed',type=Q,help='a for span, D for factor')
    parser.add_argument('--limit',type=int,default=500,help='number of attempted bases, 0 disables')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    out,stats = solve(args.B,args.fixed,args.direction,args.limit)
    print(stats)
    if out is None:
        parser.exit(2,'UNKNOWN: basis budget reached\n')
    if args.output:
        save(args.output,out)
    print('EXACT',args.direction,args.B,out['a'],out['D'],len(out['nodes']),'states')
