"""Optional acceleration: transfer a tight system at a sampled rational optimum.

No inference is made from the success or failure of the linear solve. Every
candidate is checked again at the requested algebraic number, using only the
standard library. SymPy is used here for exact elimination in the simple field.
"""
from fractions import Fraction as Q

import sympy as sy

from certificate import Policy


def constraints(table, a, D, one):
    """Yield equality candidates (terms, rhs), including all tight price tests."""
    B = table['B']
    for i,q in enumerate(table['nodes']):
        t = (i,-1)
        yield [(t,one)],one
        yield [(t,one)],D
        for x in range(B+1):
            y = (i,x)
            yield [(y,one)],one*0
            if x:
                yield [(y,one),((i,x-1),-one)],one*0
                if not q['n']:
                    yield [(y,one),((i,x-1),-one)],D
                else:
                    yield [(y,one),((i,x-1),-one),(t,-one)],one*0
            yield [((q['up'],x),one),((i,max(0,x-1)),-one)],one*0
            if q['n']:
                yield [((q['down'],x),one),(y,-one),(t,-a)],one*0
                if x:
                    yield [((q['down'],x-1),one),(y,-one),(t,one-a)],one*0


def eliminate(K, eqs, sample):
    """Sparse forward elimination. Keep free coordinates at their sampled value."""
    pivots = {}
    for terms,rhs in eqs:
        row = {}
        for k,c in terms:
            row[k] = row.get(k,K.zero)+c
        while row:
            i = min(row)
            u = row.pop(i)
            if not u:
                continue
            if i in pivots:
                q,v = pivots[i]
                for j,b in q.items():
                    row[j] = row.get(j,K.zero)-u*b
                rhs -= u*v
            else:
                pivots[i] = {j:c/u for j,c in row.items() if c},rhs/u
                break
        else:
            if rhs:
                return None
    x = {k:K.convert(v) for k,v in sample.items()}
    for i in sorted(pivots,reverse=True):
        row,rhs = pivots[i]
        for j,b in row.items():
            rhs -= b*x[j]
        x[i] = rhs
    return x


def transfer(table,root,D):
    X = sy.Symbol('x')
    if 'rational' in root:
        K = sy.QQ
        a = K.convert(Q(root['rational']))
        def encode(n):
            return str(n)
    else:
        f = sy.Poly(sum(v*X**i for i,v in enumerate(root['polynomial'])),X)
        l,r = map(sy.Rational,root['interval'])
        target = [i for i,((u,v),_) in enumerate(f.intervals())
                  if max(l,u)<min(r,v) and f.eval(max(l,u))*f.eval(min(r,v))<0]
        if len(target)!=1:
            return None
        K = sy.QQ.algebraic_field(sy.CRootOf(f,target[0]))
        a = K.unit
        def encode(n):
            c = [str(q) for q in n.to_list()[::-1]]
            return c if len(c)>1 else (c or ['0'])[0]
    old = Policy(table)
    sample = {(i,x):v for i,(_,t,p) in enumerate(old.values) for x,v in enumerate([t,*p],-1)}
    before = constraints(table,old.a,old.D,Q(1))
    after = constraints(table,a,K.convert(Q(D)),K.one)
    active = [b for (terms,rhs),b in zip(before,after,strict=True)
              if sum(c*sample[k] for k,c in terms)==rhs]
    values = eliminate(K,active,sample)
    if values is None:
        return None
    rows = []
    for i,raw in enumerate(table['nodes']):
        rows.append(dict(raw,t=encode(values[i,-1]),P=[encode(values[i,x]) for x in range(old.B+1)]))
    candidate = dict(B=old.B,D=str(D),a=encode(a),target=root,nodes=rows)
    if 'rational' not in root:
        candidate['field'] = root
    try:
        Policy(candidate)
        return candidate
    except ValueError:
        return None
