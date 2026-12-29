"""Recover both endpoint equations from column bounds before reading the tables.

Companion sensitivity check. SymPy is only used for exact rational functions,
univariate polynomials and matrices. The existence of the necessary inequalities
is proved in the paper and Lean. This code does not infer necessity from a graph.
"""
import json
from pathlib import Path
import sympy as s

DATA = Path(__file__).resolve().parents[1]/'data'
Q = s.Rational


def check(ok):
    if not ok:
        raise ArithmeticError('failed symbolic check')


def returns(B, a, D, ceiling, floor_steps=()):
    # If delta = ceiling - r0 >= 0 then the tail starts at C - delta.
    # Delta cancels from the lower bound for the stock-one cutoff.
    C = ceiling - B*D
    rows = []
    for j in range(1, B):
        l = s.cancel((ceiling-C-(B-j)*D)/a)
        uncapped = s.cancel(C-j*l)
        p = s.Integer(1) if j in floor_steps else uncapped
        rows.append((s.cancel(C), l, uncapped, p))
        C = s.cancel(C+a*p)
    return C, rows


def four():
    a, y = s.symbols('a y')
    lo, hi = Q(3610, 1000), Q(3611, 1000)

    def positive(expr):
        # y/(1+y) maps [0,infinity) onto [0,1). Positive coefficients
        # after clearing denominators certify the entire band. Test hi too.
        f = s.cancel(s.sympify(expr).subs(a, (lo+hi*y)/(1+y)))
        num, den = s.fraction(f)
        for g in (num, den):
            check(all(c > 0 for c in s.Poly(g, y).all_coeffs()))
        check(s.sympify(expr).subs(a, hi) > 0)

    # Starting with r4 = 0, upper recursion b <- b + a max(1,b/4).
    bound = s.Integer(0)
    for i in range(4):
        if i == 3:
            R = bound
        if i < 2:
            positive(4-bound)
            bound += a
        else:
            positive(bound-4)
            bound = s.expand(bound*(1+a/4))
    final, rows = returns(4, a, 6, bound, (1,))
    for j, (C, l, uncapped, p) in enumerate(rows, 1):
        positive(l-1)
        positive(1-uncapped if j==1 else uncapped-1)
    # r1 >= r0 - a R/4 = R - delta. The final tail gives r1 <= final - delta.
    result = s.Poly(s.cancel(final-R), a)
    check(result.LC() > 0)
    f = result.monic()
    check(f.eval(lo) < 0 < f.eval(hi))
    check(all(x > 0 for x in f.shift(3).all_coeffs()[:-1]))
    check(f.set_domain(s.GF(5)).is_irreducible)
    print('B4 last-column excess:', s.factor(result.as_expr()))
    print('B4 verified whole band, unique root above 3, irreducible mod 5')
    cert = json.loads((DATA/'b4-D6.json').read_text())
    check(f.all_coeffs()[::-1] == cert['field']['polynomial'])
    vectors = []
    for node in cert['nodes']:
        if not node['n']:
            continue
        t = node['t']
        v = list(map(Q, t if isinstance(t, list) else [t]))
        vectors.append(v+[0]*(5-len(v)))
    M = s.Matrix(vectors)
    idx = M.T.rref()[1]
    det = M.extract(idx, range(5)).det()
    check(det != 0)
    print('B4 nonempty threshold minor (positive-stock order)', idx, 'det', det)


def five():
    D = s.Symbol('D')
    # First return imposes h/5 <= r1 - 5h with h = (r0-r1)/5.
    R = 40
    ceiling = (1 + Q(5, 5+Q(1, 5))) * R
    final, rows = returns(5, 5, D, ceiling)
    # With delta = ceiling - r0, necessarily
    # final - delta >= r1 >= (26/51)(ceiling - delta).
    eq = s.Poly(final-R, D)
    check(eq.degree() == 1 and eq.LC() < 0)
    span = -eq.TC()/eq.LC()
    check(5*span-R > 25)
    print('B5 last-column excess (active branch):', s.factor(eq.as_expr()))
    print('B5 zero:', span)
    # For higher D, l increases and p = max(1,C-j*l) can only decrease.
    # C therefore stays strictly below its contact value, even after clipping.
    h = (ceiling-R)/5
    one, two = {h}, {s.Integer(4), h/5}
    for j, row in enumerate(rows, 1):
        C, l, _, p = (w.subs(D, span) for w in row)
        check(l>1 and p>1 and C+(5-j)*span < 5*span)
        one.add(l)
        two.add(p)
    check(len(one) == 5 and len(two) == 6)
    # A common stock-three refill successor would have cutoff 1.
    lower = Q(R-(4*4+5),5)
    upper = (h/5+5)/2
    check(lower > upper > 1)
    print('B5 impossible common successor: lower', lower, 'upper', upper)
    print('B5 forced counts by stock:', (1,len(one),len(two),3,1,1))
    cert = json.loads((DATA/'b5-a5.json').read_text())
    check(span == Q(cert['D']) and Q(cert['a']) == 5)


if __name__ == '__main__':
    four()
    five()
    print('PASS')
