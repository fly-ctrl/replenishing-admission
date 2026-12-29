"""Recover determinant witnesses of all seven endpoints without an SMT call.

The saved feasible tables supply a topology and a starting point. Move to an
actual vertex on the same face and recover it from a square basis. This checks
the implementation of Section 5.2, not global optimality over other tables.
"""
from fractions import Fraction as Q
from basis import (System, U, HOME, sy, evaluate, points, RING, solve, lower,
                   Policy, read, require)
from validate import physical_graph
from algebra import Root


def singular_at_candidate():
    """A genuine basis over Q(u), singular at the candidate 1 + sqrt(2)."""
    graph = [(3,0,1,False),(2,0,2,True),(1,1,3,True),(0,2,None,False)]
    system = System(3,6,'factor',graph)
    rows = [4,11,13,15,16,28,29,31,35,36,37,39,42,46]
    d,y,s = system.border(rows,range(system.n))
    require(d == RING.from_sympy(1+2*U-U**2), 'unexpected minor')
    point = next(p for p in points(d) if lower(Q(2),p))
    root = Root(point).gen
    require(root>2 and root<3 and evaluate(d,root)==0, 'wrong isolate')
    require(any(k and evaluate(k,root)==0 for k in s), 'no candidate generator')
    require(system.table(point,d,y,s) is None, 'inverted a singular basis')
    reducible = Root(dict(polynomial=[6,-2,-3,1],interval=[1,2])).gen
    require(not (reducible*reducible-2) and bool(reducible), 'algebraic zero')
    print('singular 14-by-14 minor at 1+sqrt(2) skipped PASS')


def invert(x):
    require(x!=0,'zero denominator')
    if isinstance(x,Q):
        return 1/x
    name = x.root
    def poly(p):
        return sy.Poly(list(reversed(p)),U,domain='QQ')
    c = sy.invert(poly(x.vec),poly(name.p))
    y = name(list(map(str,c.all_coeffs()[::-1])))
    require(x*y==1,'bad inverse')
    return y


def replay(file):
    data = read(file)
    pol = Policy(data)
    graph = [(r['n'],r['up'],r.get('down'),bool(r['n'] and t>1))
             for r,(_,t,_) in zip(data['nodes'],pol.values,strict=True)]
    inv = 'target' in data
    u = pol.a if inv else pol.D
    point = data['target'] if inv else pol.D
    sys = System(pol.B,Q(data['D'] if inv else data['a']),'factor' if inv else 'span',graph)
    values = [pol.values[i][1] if j<0 else pol.values[i][2][j] for i,j in sys.names]+[Q(1)]
    slack = [sum((evaluate(k,u)*x for k,x in zip(r,values,strict=True) if k),Q(0))
             for r in sys.M.to_list()]
    require(all(v>=0 for v in slack),'infeasible initial assignment')
    active = [j for j,v in enumerate(slack) if v==0]
    M = sys.M.extract(active,range(sys.n))
    # The pivot minors selected over Q(u) must also be regular at the root.
    rows = [active[i] for i in M.transpose().rref()[1]]
    cols = list(M.rref()[1])
    rank = len(rows)
    for j in sorted(set(range(sys.n))-set(cols)):
        d,_,direction = sys.border(rows,cols,j)
        require(evaluate(d,u)!=0,'selected singular minor')
        move = [evaluate(k,u) for k in direction]
        require(all(move[i]==0 for i in active),'left face')
        # Follow a nonzero null vector until the first new contact.
        k = None
        for i,rate in enumerate(move):
            if rate<0 and (k is None or slack[i]*(-move[k])<slack[k]*(-rate)):
                k = i
        require(k is not None,'unexpected unbounded ray')
        step = slack[k]*invert(-move[k])
        slack = [v+step*q for v,q in zip(slack,move,strict=True)]
        require(slack[k]==0 and all(v>=0 for v in slack),'bad face step')
        active = [i for i,v in enumerate(slack) if v==0]
        rows.append(k)
        cols.append(j)
    require(len(rows)==sys.n,'incomplete vertex')
    det,num,signs = sys.border(rows,range(sys.n))
    require(evaluate(det,u)!=0,'singular final basis')
    require(all(not k or k.degree()<=len(graph) for k in [det,*signs]),'degree bound')
    require(all(evaluate(p,u)==s*evaluate(det,u) for p,s in zip(signs,slack,strict=True)),
            'reconstructed slacks')
    contact = next(p for p in signs if p and evaluate(p,u)==0)
    candidates = list(points(contact))
    require(point in candidates,'missing projected contact')
    out = sys.table(point,det,num,signs)
    Policy(out)
    physical_graph(out)
    found = point['polynomial'] if isinstance(point,dict) else str(point)
    print(file.name,'constraints',sys.K,'variables',sys.n,'initial rank',rank,
          'vertex rank',len(rows),'projected',found,'PASS',flush=True)


if __name__=='__main__':
    singular_at_candidate()
    for f in sorted((HOME/'data').glob('*.json')):
        replay(f)
    for B,num,side in [(1,'22/7','span'),(1,'57/4','factor'),(2,'1','span'),(3,'1','factor')]:
        result,stats = solve(B,Q(num),side,limit=500)
        require(result is not None and Policy(result).a==Policy(result).D==Q(num),'exact regression')
        print('global',B,num,side,stats)
    require(solve(2,Q(5),'factor',1)[0] is None,'interrupted search')
    pool = list(points(RING.from_sympy((U**2-2)*(U**2-3)*(U-1))))
    from functools import cmp_to_key
    seq = sorted(pool,key=cmp_to_key(lambda x,y:int(lower(y,x))-int(lower(x,y))))
    require(len(seq)==5 and seq[2]==Q(1) and seq[3]['polynomial']==[-2,0,1] and
            all(lower(x,y) and not lower(y,x) for x,y in zip(seq,seq[1:])),'root ordering')
    alias = dict(polynomial=[-2,0,1], interval=['7/5','3/2'])
    also = dict(polynomial=[6,-2,-3,1], interval=['1','2'])
    for x in (seq[3],alias,also):
        for y in (seq[3],alias,also):
            require(not lower(x,y), 'failed to recognize identical roots')
    print('budget, root order and overlapping equal-root controls PASS')
    print('PASS')
