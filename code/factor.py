"""Exact minimum competitive factor for rational price span D.

A rational-function fit suggests candidates. Every suggestion has to pass
two exact tests: no viable policy below the root, and a closed table at the
root. A fair polynomial enumeration supplies a complete (expensive) fallback.
The practical defaults impose time, depth and stage limits and can say UNKNOWN.
"""
from __future__ import annotations
import argparse
import itertools
import math
from collections import deque
from fractions import Fraction as Q
from pathlib import Path
import time

import sympy as sy
import z3 as z

from certificate import Policy, require, save, read
from search import Frontier, R, Skeleton, Unresolved, frac
from algebra import Root, evaluate
from transfer import transfer

X = sy.Symbol('x')


def sr(q):
    return sy.Rational(q.numerator,q.denominator)


def rational(q):
    return {'rational':str(Q(q))}


def polynomial(p, lo, hi):
    """Primitive irreducible polynomial and isolating interval (open)."""
    poly = sy.Poly(p, X, domain=sy.QQ).clear_denoms(convert=True)[1].primitive()[1]
    if poly.LC()<0:
        poly = -poly
    require(poly.degree()>=2 and poly.is_irreducible,'expected a nonlinear irreducible polynomial')
    d = dict(polynomial=[int(v) for v in poly.all_coeffs()[::-1]],
             interval=[str(lo),str(hi)])
    Root(d)
    return d


def conditions(A,root,strict):
    if 'rational' in root:
        q = R(root['rational'])
        return A<q if strict else A==q
    field = Root(root)
    p = R(0)
    for k in field.p[::-1]:
        p = p*A+R(k)
    l,r = R(field.l),R(field.r)
    if strict:
        left = p>0 if evaluate(field.p,field.l)>0 else p<0
        return z.Or(A<=l,z.And(A<r,left))
    return z.And(A>l,A<r,p==0)


def number(q):
    """Translate one exact solver number; no decimal parsing."""
    v = z.simplify(q)
    if z.is_rational_value(v) or z.is_int_value(v):
        return sr(frac(v))
    if z.is_algebraic_value(v):
        poly = sum(int(str(c))*X**i for i,c in enumerate(v.poly()))
        return sy.CRootOf(poly,v.index()-1)
    raise Unresolved('non-algebraic expression in model')


def represented(vals):
    """Return coefficients in a common real number field, ascending powers.

    A floating estimate can select an interval for the optional primitive
    element. It supplies no acceptance test: the result must satisfy all
    original inequalities including the target, in algebra.py.
    """
    def qstr(x):
        return str(Q(int(x.numerator),int(x.denominator)))
    roots = list(dict.fromkeys(v for v in vals if not v.is_Rational))
    if not roots:
        return None,{q:str(q) for q in set(vals)}

    def convert(gen):
        K = sy.QQ.algebraic_field(gen)
        out = {}
        for v in dict.fromkeys(vals):
            if v.is_Rational:
                out[v] = str(v)
            else:
                out[v] = [qstr(a) for a in K.from_sympy(v).to_list()[::-1]]
        return out
    gen = roots[0]
    try:
        out = convert(gen)
    except (sy.polys.polyerrors.CoercionFailed,sy.polys.polyerrors.IsomorphismFailed):
        gen = sy.to_number_field(roots).as_expr()
        out = convert(gen)
    p = sy.Poly(sy.minpoly(gen,X),X)
    intervals = p.intervals()
    digits = 32
    while True:
        g = gen.evalf(digits)
        valid = [(l,u) for (l,u),_ in intervals if l<g<u]
        if len(valid)==1:
            return polynomial(p,*valid[0]),out
        digits *= 2


def table(S, model, D, requested):
    """Extract exactly one common successor for all columns at each edge."""
    def yes(e):
        v = z.simplify(model.eval(e,model_completion=True))
        require(z.is_true(v) or z.is_false(v),'non-Boolean evaluation')
        return z.is_true(v)
    def value(e):
        return number(model.eval(e,model_completion=True))
    a = value(S.A)
    entries = {}
    nums = [a]
    todo = deque([(S.B,'')])
    while todo:
        k = todo.popleft()
        if k in entries:
            continue
        n,t,row = S.rows[k]
        q = entries[k] = dict(n=n,t=value(t),P=[value(x) for x in row])
        nums.extend([q['t'],*q['P']])
        for step in (['up','down'] if n else ['up']):
            up = step=='up'
            stock = min(S.B,n+1) if up else n-1
            for j,(m,_,target) in S.rows.items():
                if m==stock and yes(S.on[j]) and yes(S.edge(k,up,target)):
                    q[step] = j
                    todo.append(j)
                    break
            else:
                raise Unresolved('model lacks a common successor')
    field,decode = represented(nums)
    index = {k:i for i,k in enumerate(entries)}
    for q in entries.values():
        q['up'] = index[q['up']]
        if q['n']:
            q['down'] = index[q['down']]
        q['P'] = [decode[x] for x in q['P']]
        q['t'] = decode[q['t']]
    data = dict(B=S.B,D=str(D),a=decode[a],nodes=list(entries.values()),target=requested)
    if field:
        data['field'] = field
    Policy(data)                # fresh signs and arithmetic, without SymPy or SMT
    return data


def attempt(B, D, root, strict, timeout, depth, verbose=False):
    """Return (feasible, table or None, expansion depth).

    A strict SAT result only refutes the guess and need not be exported.
    Closure is an extra SUFFICIENT query. Its failure never proves a lower bound.
    """
    lra = (not strict and 'rational' in root)
    logic = 'QF_LRA' if lra else 'QF_NRA'
    A = R(root['rational']) if lra else z.Real('ratio')
    o = z.Solver()
    def fresh(ms):
        solver = (z.Tactic('qfnra-nlsat').solver() if logic=='QF_NRA' else z.SolverFor(logic))
        solver.set(timeout=ms)
        solver.add(o.assertions())
        return solver
    S = Skeleton(B,A,R(D),o,True)
    o.add(A<=R(D),conditions(A,root,strict))
    level = 0
    while True:
        now = time.perf_counter()
        check = fresh(timeout)
        r = check.check()
        if verbose:
            print('strict' if strict else 'equal',level,len(S.rows),r,
                  round(time.perf_counter()-now,3),flush=True)
        if r==z.unsat:
            return False,None,level
        if r!=z.sat:
            raise Unresolved('necessary query returned unknown: '+check.reason_unknown())
        if S.open:
            # This optional SAT shortcut may be skipped or time out. For
            # a strict query the useful answer is usually the next UNSAT.
            budget = 120 if strict else 2500
            final = fresh(min(budget,timeout) if timeout else budget)
            final.add(S.closure_constraints(level+2))
            r = final.check()
            if r==z.sat:
                return True,None if strict else table(S,final.model(),D,root),level
        else:
            return True,None if strict else table(S,check.model(),D,root),level
        if depth and level>=depth:
            raise Unresolved('depth limit reached')
        S.advance(list(S.open))
        level += 1


def certify(B,D,root,timeout,depth,verbose=False,sources=()):
    possible,_,lower = attempt(B,D,root,True,timeout,depth,verbose)
    if possible:
        return None
    for table in sources:
        out = transfer(table,root,D)
        if out:
            out['derivation'] = dict(strict_depth=lower,source_factor=str(table['a']))
            return out
    ok,out,upper = attempt(B,D,root,False,timeout,depth,verbose)
    if not ok:
        return None
    out['derivation'] = dict(strict_depth=lower,table_depth=upper)
    return out


def roots_between(p,lo,hi):
    """Use exact isolation. Rational endpoints are included."""
    if p==0:
        return
    for f,_ in sy.Poly(p,X,domain='QQ').factor_list()[1]:
        if f.degree()==1:
            q = Q(str(-f.nth(0)/f.nth(1)))
            if lo<=q<=hi:
                yield rational(q)
        else:
            for (a,b),_ in f.intervals():
                left, right = max(a,sr(lo)), min(b,sr(hi))
                if left<right and f.eval(left)*f.eval(right)<0:
                    yield polynomial(f,a,b)


def fit(samples,D,lo,hi,total):
    """Interpolate both sides separately. No fit is used as a proof."""
    for side in (False,True):
        points = [(sr(a),sr(d)) for a,d in samples if (d>=D)==side]
        if not points:
            continue
        for degree in range(1,min(len(points),total+1)):
            for n in range(degree+1):
                try:
                    f = sy.rational_interpolate(points[-degree-1:],n,X=X)
                except (ValueError,ZeroDivisionError):
                    continue
                if len(points)<=degree+1:
                    continue
                check_x,check_y = points[-degree-2]
                if f.subs(X,check_x)!=check_y:
                    continue
                err = sy.cancel(f-sr(D))
                num = sy.fraction(err)[0]
                if num==0 or not num.has(X):
                    continue
                yield from roots_between(num,lo,hi)


def exhaustive(height,lo,hi):
    """A fair enumeration by max(degree, coefficient height)."""
    H = height
    for d in range(1,H+1):
        for leading in range(1,H+1):
            for c in itertools.product(range(-H,H+1),repeat=d):
                if not c[0] or max(d,leading,*map(abs,c))!=H or math.gcd(leading,*c)!=1:
                    continue
                coeffs = (*c,leading)
                # The eventual minimal polynomial has a simple real root.
                # Do not prune by a sign test: the bracket could contain others.
                p = sum(a*X**i for i,a in enumerate(coeffs))
                yield from roots_between(p,lo,hi)


def solve(B,D,timeout=30000,depth=10,stages=3,verbose=False):
    require(type(B) is int and B>=1 and D>=1,'bad input')
    D = Q(D)
    lo,hi = Q(1),D
    seen = set()
    tables = []
    def try_guess(root):
        key = (tuple(root.get('polynomial',[])),tuple(root.get('interval',[])),root.get('rational'))
        if key in seen:
            return None
        seen.add(key)
        if verbose:
            print('checking',root,flush=True)
        return certify(B,D,root,timeout,depth,verbose,reversed(tables[-6:]))
    def score(root):
        if 'rational' in root:
            return len(root['rational'])
        return sum(len(str(x)) for x in root['polynomial'])
    # A greedy certificate is often optimal. For larger D, avoid testing
    # an implausible direct guess before the first rational interpolation.
    if B==1 or D==1 or D<=2:
        ans = try_guess(rational(D))
        if ans:
            return ans
    samples = []
    stage = 0
    while not stages or stage<stages:
        stage += 1
        for _ in range(12):
            q = (lo+hi)/2
            front = Frontier(B,q)
            ans = front.run(timeout,0,False)
            Dq = ans['D']
            tables.append(ans)
            if Dq >= D:
                hi = q
            else:
                lo = q
            samples.append((q,Dq))
            if Dq==D:
                exact = try_guess(rational(q))
                if exact:
                    return exact
        if hi==D:
            ans = try_guess(rational(D))
            if ans:
                return ans
        for candidates in (sorted(fit(samples,D,lo,hi,2*stage+4),key=score),exhaustive(stage,lo,hi)):
            for root in candidates:
                solution = try_guess(root)
                if solution:
                    return solution
    raise Unresolved('candidate stage limit reached')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('B',type=int)
    p.add_argument('D',type=Q)
    p.add_argument('--timeout',type=int,default=30000,help='per main query in ms, zero disables')
    p.add_argument('--depth',type=int,default=10,help='max expansion levels, zero disables')
    p.add_argument('--stages',type=int,default=3,help='max candidate stages, zero disables')
    p.add_argument('--output',type=Path)
    p.add_argument('--recheck',type=Path,help='check a table and replay its lower bound')
    p.add_argument('--verbose',action='store_true')
    args = p.parse_args()
    require(min(args.timeout,args.depth,args.stages)>=0,'bad limit')
    try:
        if args.recheck:
            data = read(args.recheck)
            checked = Policy(data)
            require(checked.B==args.B and checked.D==args.D,'wrong game')
            smaller,_,_ = attempt(args.B,args.D,data['target'],True,args.timeout,args.depth,args.verbose)
            require(not smaller,'not minimal')
        else:
            data = solve(args.B,args.D,args.timeout,args.depth,args.stages,args.verbose)
    except Unresolved as exc:
        p.exit(2,f'UNKNOWN: {exc}\n')
    print('EXACT',args.B,args.D,data['target'],len(data['nodes']),'strict UNSAT, table PASS')
    if args.output:
        save(args.output,data)

if __name__=='__main__':
    main()
