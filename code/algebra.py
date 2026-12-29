"""Small exact checker for certificates over a single named real root.

Standard library only. Coefficients are listed in ASCENDING powers. The
defining polynomial need not be irreducible. Sturm counts and gcd distinguish
a true zero at the named root from a very small nonzero number.
"""
from fractions import Fraction as Q
from functools import total_ordering


def trim(p):
    p = list(p)
    while p and not p[-1]:
        p.pop()
    return tuple(p)


def rem(p, q):
    if not q:
        raise ZeroDivisionError()
    while len(p) >= len(q):
        k = len(p)-len(q)
        d = p[-1]/q[-1]
        p = trim((*p[:k], *(a-d*b for a,b in zip(p[k:],q))))
    return p


def gcd(p, q):
    while q:
        p,q = q,rem(p,q)
    return p


def evaluate(p, x):
    y = Q(0)
    for a in reversed(p):
        y = y*x+a
    return y


def sign(x):
    return int(x>0)-int(x<0)


def count(p, l, r):
    """Distinct roots in an interval whose endpoints are not roots."""
    if not p or not l<r or evaluate(p,l)==0 or evaluate(p,r)==0:
        raise ValueError('invalid root-count interval')
    q = trim(i*p[i] for i in range(1,len(p)))
    seq = [p]
    while q:
        seq.append(q)
        p,q = q, tuple(-x for x in rem(p,q))
    def changes(x):
        sig = list(filter(None,(sign(evaluate(f,x)) for f in seq)))
        return sum(a!=b for a,b in zip(sig,sig[1:]))
    return changes(l)-changes(r)


def parse(x):
    if isinstance(x,Q) or type(x) in (str,int):
        return Q(x)
    raise TypeError('exact integer or rational string required')


class Root:
    def __init__(self, description):
        if not isinstance(description,dict) or any(
                type(description.get(k)) not in (list,tuple) for k in ('polynomial','interval')):
            raise ValueError('expected a polynomial and interval as arrays')
        self.p = trim(map(parse,description['polynomial']))
        self.l,self.r = map(parse,description['interval'])
        if (len(self.p)<2 or count(self.p,self.l,self.r)!=1 or
                evaluate(self.p,self.l)*evaluate(self.p,self.r)>=0):
            raise ValueError('not a sign-changing isolating interval')
        self.cache = {}

    def __call__(self, x):
        if isinstance(x,Element) and x.root is self:
            return x
        if type(x) in (tuple,list):
            return Element(self, trim(map(parse,x)))
        return Element(self, trim([parse(x)]))

    @property
    def gen(self):
        return self([0,1])

    def refine(self):
        if self.l==self.r:
            return
        mid = (self.l+self.r)/2
        u = evaluate(self.p,mid)
        if not u:
            self.l = self.r = mid
        elif evaluate(self.p,self.l)*u>0:
            self.l = mid
        else:
            self.r = mid

    def sign_at(self,p):
        if not p:
            return 0
        if len(p)==1:
            return sign(p[0])
        if self.l==self.r:
            return sign(evaluate(p,self.l))
        if p not in self.cache:
            g = gcd(p,self.p)
            if len(g)>1 and count(g,self.l,self.r)==1:
                self.cache[p] = 0
            else:
                while True:
                    lo = hi = Q(0)
                    for a in reversed(p):
                        ends = (lo*self.l,lo*self.r,hi*self.l,hi*self.r)
                        lo,hi = min(ends)+a,max(ends)+a
                    if lo>0 or hi<0:
                        self.cache[p] = 1 if lo>0 else -1
                        break
                    self.refine()
        return self.cache[p]


@total_ordering
class Element:
    def __init__(self,root,vec):
        self.root = root
        self.vec = rem(vec,root.p)

    def __neg__(self):
        return Element(self.root,tuple(-x for x in self.vec))

    def __add__(self,other):
        w = self.root(other).vec
        z = list(self.vec) + [Q(0)]*max(0,len(w)-len(self.vec))
        for i,v in enumerate(w):
            z[i] += v
        return Element(self.root,trim(z))

    __radd__ = __add__

    def __sub__(self,other):
        return self + (-self.root(other))

    def __rsub__(self,other):
        return self.root(other) - self

    def __mul__(self,other):
        w = self.root(other).vec
        z = [Q(0)]*(len(self.vec)+len(w))
        for i,a in enumerate(self.vec):
            for j,b in enumerate(w):
                z[i+j] += a*b
        return Element(self.root,trim(z))

    __rmul__ = __mul__

    def __eq__(self,other):
        try:
            return self.root.sign_at((self-other).vec)==0
        except TypeError:
            return False

    def __lt__(self,other):
        return self.root.sign_at((self-other).vec)<0

    def __bool__(self):
        # The defining polynomial may be reducible. A nonempty vector
        # need not have a nonzero value at this particular real root.
        return self.root.sign_at(self.vec) != 0

    def __repr__(self):
        return 'at_root('+','.join(map(str,self.vec))+')'
