"""Independent exact audit of hand calculations in Sections 5--7.

Uses only integer/fraction arithmetic and the JSON data. It does not call the
policy checker, import the algebraic-number library or run a solver.
"""
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path

DATA = Path(__file__).resolve().parents[1]/'data'
POLY = [-1392,-1056,-52,65,13,1]


def check(ok,what):
    if not ok:
        raise ArithmeticError(what)


def P(x):
    return sum(a*x**i for i,a in enumerate(POLY))


def poly_mod():
    # X^25-X modulo the monic quintic reduced mod 5, ascending coefficients
    f = [-2,-1,-2,0,-2,1]
    check(all((a-b)%5==0 for a,b in zip(f,POLY,strict=True)),'mod 5 reduction')
    v = [0,-1]+23*[0]+[1]
    for i in range(25,4,-1):
        m = v[i]
        for j,c in enumerate(f):
            v[i-5+j] -= c*m
    r = [-1,1,2,2,2]
    check([x%5 for x in v]==[x%5 for x in r]+21*[0],'Frobenius remainder')
    z = [0]*7
    for a,b in (([-2,-1],f),([-2,2,-2],r)):
        for i,c in enumerate(a):
            for j,d in enumerate(b):
                z[i+j] += c*d
    check([x%5 for x in z]==[1]+[0]*6,'coprimality identity')
    print('mod 5: polynomial, X^25-X remainder and Bezout identity PASS')


def band():
    translated = [sum(POLY[i]*comb(i,j)*3**(i-j) for i in range(j,6)) for j in range(6)]
    check(translated==[-1977,2196,1505,311,28,1],'translated polynomial')
    check(P(Q(361065288347,10**11))<0<P(Q(361065288348,10**11)),'narrow bracket')
    a,b = Q('3.610'),Q('3.611')
    R = lambda v: 2*v+v*v/2
    check(Q('13.73605')<=R(a)<=R(b)<=Q('13.741661'),'R')
    Z = lambda v: R(v)*(1+v/4)-24
    m,n = Q('2.1328'),Q('2.147')
    l,h = Q('1.661'),Q('1.6621')
    g,k = Q('1.094'),Q('1.115')
    check(m<=Z(a)<=Z(b)<=n and l<=6/b<=6/a<=h,'Z, u')
    check(g<=m+a+2-4*h<=n+b+2-4*l<=k,'p')
    check(n-l<1<2*l-1 and 3*l-1-k>1,'first price, v and w')
    check(m+a*(1+g)-3*(3*h-1-g)>1,'q')
    # After the outer multiplication by a, both polynomials have degree <=5.
    for t in map(Q,range(1,7)):
        u = 6/t
        p = Z(t)+t-2*(2*u-1)
        q = Z(t)+t*(1+p)-3*(3*u-1-p)
        check(P(t)==8*(t*R(t)/4+t*(1+p+q)-24),'pressure identity')
    print('quintic: shift, bracket, outer band and polynomial identity PASS')


def ranks():
    raw = json.loads((DATA/'b4-D6.json').read_text())
    check(raw['field']['polynomial']==POLY,'table field')
    # Rational rank by independent row reduction of the threshold vectors.
    pivots = {}
    states = []
    for i,row in enumerate(raw['nodes']):
        t = row['t']
        v = list(map(Q,t if type(t) is list else [t]))
        check(len(v)<=5,'unreduced element')
        v += [Q(0)]*(5-len(v))
        for c in range(5):
            if not v[c]:
                continue
            if c not in pivots:
                pivots[c] = [e/v[c] for e in v]
                states.append(i)
                break
            v = [a-v[c]*b for a,b in zip(v,pivots[c],strict=True)]
    check(len(pivots)==5,'quintic rank')
    five = json.loads((DATA/'b5-a5.json').read_text())
    check(all(Q(d['t'])>=1 for d in five['nodes']),'rational prices')
    print('price dimensions: B4 5, independent state indices',states,'B5 1 PASS')


def returns():
    L,U = 70577,1046900
    R1 = 40*L
    R0 = Q(51*R1,26)
    Z = R0-5*U
    check((R0,R1,Z)==(5537580,2823080,303080),'first return')
    check(5*U-R1>25*L,'initial slope exceeds 5L')
    one = [(R0-R1)/5]
    two = [4*L,one[0]/5]
    check(one[0]==542900 and R1-5*one[0]==two[1]==108580,'first cutoffs')
    S = 0
    rows = []
    for j in range(1,5):
        b = Z+5*S
        t = j*U//5-S
        p = b-j*t
        check(L<min(t,p) and b+(5-j)*U<5*U,'strict interval')
        check(b+(5-j)*U+5*t==R0,'return contact')
        rows.append(tuple(map(int,(j,S,b,t,p,S+p))))
        one.append(t)
        two.append(p)
        S += p
    check(rows==[(1,0,303080,209380,93700,93700),
                 (2,93700,771580,325060,121460,215160),
                 (3,215160,1378880,412980,139940,355100),
                 (4,355100,2078580,482420,148900,504000)],'return table')
    check(5*U==Q(25,51)*R0+5*S==5234500 and Z+5*S==R1,'endpoint')
    check(len(set(one))==5 and len(set(two))==6,'distinct cuts')
    high,low = 16*L+5*L,two[1]+5*L
    check(high==1482117 and low==461465,'common successor')
    check(Q(R1-high,5)==Q('268192.6')>low/2==Q('230732.5')>L,'contradiction')
    cert = json.loads((DATA/'b5-a5.json').read_text())
    for n,cuts in [(1,one),(2,two),(3,[2*L,L,L])]:
        seen = [Q(x['t'])*L for x in cert['nodes'] if x['n']==n]
        for c in cuts:
            seen.remove(c)
    print('B5: contacts, four returns, distinct prices, collision, 17-state lower bound PASS')


if __name__=='__main__':
    poly_mod()
    band()
    ranks()
    returns()
    print('PASS')
