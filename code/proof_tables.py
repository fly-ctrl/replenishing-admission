"""Derive the paper's short expressions, check every cell and compute margins.

The two tables are authoritative in data/. This script checks their compact
renderings, all integer/interval inequalities and the exact scale factors.
"""
from fractions import Fraction as Q
from pathlib import Path
import argparse
from certificate import Policy, read, require

ROOT = Path(__file__).resolve().parents[1]


def render4(g):
    a = g.a
    h = a*Q(1,2)+a*a*Q(1,8)
    z = (4+a)*h-24
    b = a*Q(1,2)
    u = (a*a*a*a+13*a*a*a+65*a*a-52*a-1056)*Q(1,232)
    v = 2*u-1
    p = z+a-2*v
    w = 3*u-1-p
    y = z+a*(1+p)
    q = y-3*w
    require(u*a==6 and 4*h==y+a*q,'quintic identity')
    d = {'0':0,'1':1,'6':6,'a':a,'a-1':a-1,'a-2':a-2,'a-3':a-3,
         '(a-1)/2':(a-1)*Q(1,2),'b':b,'3b':3*b,'2a':2*a,
         'h':h,'2h':2*h,'3h':3*h,'4h':4*h,'4h-a':4*h-a,
         'u':u,'v':v,'w':w,'p':p,'q':q,'p+v':p+v,'q+w':q+w,'q+2w':q+2*w,
         'Y':y,'Y+6':y+6,'Y-2h':y-2*h,'Y-h':y-h}
    for i in range(5):
        d[f'E_{i}'] = z+6*i
        d[f'E_{i}+a'] = z+6*i+a
    cells = [
        '1 0 0 0 0 0',
        '1 0 a-3 a-2 a-1 a',
        'b 0 b a 3b 2a',
        '1 0 0 (a-1)/2 a-1 3b',
        'h 0 h 2h 3h 4h',
        '1 0 0 h 2h 4h-a',
        '6 E_0 E_1 E_2 E_3 E_4',
        '1 0 0 0 b a',
        'u 0 E_0 E_1 E_2 E_3',
        '1 0 0 E_0 E_1 E_2',
        'v p p+v E_0+a E_1+a E_2+a',
        'p 0 p p+v E_0+a E_1+a',
        'w q q+w q+2w Y Y+6',
        'q 0 q Y-2h Y-h Y',
    ]
    require(len(cells)==len(g.values),'row count')
    for i,(_,t,P) in enumerate(g.values):
        require(tuple(d[s] for s in cells[i].split())==(t,*P),f'formula in row {i}')
    return cells


def render5(g):
    rows = []
    for _,t,P in g.values:
        items = [(z*70577) for z in (t,*P)]
        require(all(q.denominator==1 for q in items),'integer entries')
        rows.append(' '.join(map(str,items)))
    return rows


def latex(g,lines):
    text = []
    for i,(v,node) in enumerate(zip(lines,g.data['nodes'],strict=True)):
        t,*row = v.split()
        pieces = [i,node['n'],t,node['up'],node.get('down',r'\text{--}'),*row]
        text.append(' & '.join(map(str,pieces))+r' \\')
    return '\n'.join(text)+'\n'


def slack(g):
    B,a,D = g.B,g.a,g.D
    for i,(n,t,P) in enumerate(g.values):
        node = g.data['nodes'][i]
        yield t-1
        yield D-t
        U = g.values[node['up']][2]
        for x,v in enumerate(P):
            yield v
            if not i:
                yield -v
            yield P[max(0,x-1)]-U[x]
            if x:
                diff = v-P[x-1]
                yield diff
                if not n:
                    yield diff-D
                elif t>1:
                    yield diff-t
            if n:
                V = g.values[node['down']][2]
                yield v+a*t-V[x]
                if x:
                    yield v+(a-1)*t-V[x-1]


def bounds(g):
    if g.B==5:
        for y in slack(g):
            require((y*70577).denominator==1,'scale')
            yield y
    else:
        L,U,M = 361065288347,361065288348,10**11
        from algebra import evaluate
        require(evaluate(g.number.p,Q(L,M))<0<evaluate(g.number.p,Q(U,M)),'end signs')
        for y in slack(g):
            coeff = [c*232 for c in g.number(y).vec]
            require(all(c.denominator==1 for c in coeff),'scale')
            z = sum(min(c*L**j,c*U**j)*M**(4-j) for j,c in enumerate(coeff))
            require(not coeff or z>0,'interval does not separate a sign')
            yield Q(z,232*M**4)


def main(write):
    for name,key,render in [('four','b4-D6',render4),('five','b5-a5',render5)]:
        g = Policy(read(ROOT/'data'/(key+'.json')))
        rows = latex(g,render(g))
        filename = ROOT/'paper'/(name+'-rows.tex')
        if write:
            filename.write_text(rows)
        require(filename.read_text()==rows,'paper table drift')
        slacks = list(bounds(g))
        require(min(slacks)==0,'negative inequality')
        tiny = min(x for x in slacks if x)
        require(tiny>Q(1,10) if key=='b4-D6' else tiny==Q(1,70577),'margin')
        print(name,'tests',len(slacks),'tight',slacks.count(0),'least positive lower bound',tiny)
    print('PASS')


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    main(p.parse_args().write)
