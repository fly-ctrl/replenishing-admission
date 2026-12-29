"""Validate all shipped tables with no SMT, SymPy, or Lean.

1. Discard every certificate row and reconstruct the physical product graph.
2. Compare literal offline decisions, a stock DP, and the executable player.
3. Test ties, long runs, excess supply, exact signs, and adverse mutations.
4. Reproduce the Lean input tables and the finite negative example.
"""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from algebra import Root, evaluate
from certificate import Policy, read, require, rat
from adversary import demo, verify, physical
from emit import emit
from emit_quintic import emit as emit_alg

HOME = Path(__file__).resolve().parents[1]
TOTAL = Counter()


def physical_graph(data):
    """No potentials. Each vertex tracks actual machine state and OFF balance.

    Each edge carries sup(OFF - a ON) on the indicated action interval.
    A strict refusal endpoint is approached from below independently on each
    edge; a positive finite path therefore gives a genuine bad prefix.
    """
    number = Root(data['field']) if 'field' in data else rat
    B,D,a = data['B'],number(data['D']),number(data['a'])
    nodes = data['nodes']
    edges = []
    require(nodes[0]['n']==B,'initial stock')
    for i,n in enumerate(nodes):
        b,t,j = n['n'],number(n['t']),n['up']
        require(nodes[j]['n']==min(b+1,B) and 1<=t<=D,'invalid fill or price')
        if b:
            require(nodes[n['down']]['n']==b-1,'invalid spend')
        for x in range(B+1):
            s = i,x
            edges.append((s,(j,min(B,x+1)),Q(0)))
            if not b or t>1:
                # A comparator refusal is a zero loop.
                if x:
                    edges.append((s,(i,x-1),t if b else D))
            if b:
                k = n['down']
                edges.append((s,(k,x),-a*t))
                if x:
                    edges.append((s,(k,x-1),(1-a)*t))
    start = 0,B
    scores = {start:Q(0)}
    for step in range(1,1+(B+1)*len(nodes)):
        nxt = dict(scores)
        for s,d,w in edges:
            if s in scores:
                val = scores[s]+w
                if d not in nxt or nxt[d]<val:
                    require(val<=0,'strict positive prefix')
                    nxt[d] = val
        if scores==nxt:
            return len(scores),len(edges),step
        scores = nxt
    raise ValueError('reachable positive cycle')


def stock_step(B,row,p):
    after = {}
    for x,g in row.items():
        if p<0:
            options = [(min(B,x-p),g)]
        else:
            options = [(x,g)]
            if x:
                options.append((x-1,g+p))
        for n,y in options:
            if n not in after or y>after[n]:
                after[n] = y
    return after


def prefixes(pol,depth=5):
    """Enumerate all prefixes over a short alphabet, including every OFF bit."""
    B,D = pol.B,rat(pol.data['D'])
    offers = sorted({Q(1),(D+1)/2,D})
    def visit(events,physical_events,row,stock,gain,left):
        require(pol.stock==stock and pol.gain==gain,'physical accounting')
        offline = max(row.values())
        require(offline==physical(B,physical_events),'brute-force comparator')
        require(offline<=pol.a*gain,'prefix counterexample')
        TOTAL['enumerated_prefixes'] += 1
        if not left:
            return
        i,old = pol.state,pol.gain
        for p in [-1,-2,*offers]:
            b,g = stock,gain
            if p<0:
                pol.refill(-p)
                b = min(B,b-p)
                expanded = [None]*(-p)
            else:
                if pol.offer(p):
                    b -= 1
                    g += p
                expanded = [p]
            require(b>=0,'overspend')
            visit(events+[p],physical_events+expanded,stock_step(B,row,p),b,g,left-1)
            pol.state,pol.gain = i,old
    visit([],[],{B:Q(0)},B,Q(0),depth)


def stress(pol,rng):
    B,D = pol.B,rat(pol.data['D'])
    row,b,g = {B:Q(0)},B,Q(0)
    for i in range(2100):
        if i%313==0:
            p = -(10**60+i)
        elif i%29 in (0,1) or rng.randrange(9)==0:
            p = -rng.randint(1,3)
        else:
            p = 1+(D-1)*rng.choice([Q(0),Q(1),Q(rng.randrange(257),256)])
        if p<0:
            pol.refill(-p)
            b = min(B,b-p)
        elif pol.offer(p):
            b -= 1
            g += p
        row = stock_step(B,row,p)
        require(pol.stock==b and pol.gain==g and b>=0,'wrong stock or gain')
        require(max(row.values())<=pol.a*g,'long-prefix counterexample')
        TOTAL['long_prefixes'] += 1
    for i,(n,t,_) in enumerate(pol.values):
        take,j = pol.transition(i,t)
        require(take==bool(n) and j==(pol.data['nodes'][i]['down'] if n else i),'tie')
        if n and t>1:
            require(pol.transition(i,(t+1)*Q(1,2))==(False,i),'strict rejection')
        pol.state = i
        pol.refill(0)
        require(pol.state==i,'zero refill')
        j = i
        for m in range(2*B+8):
            pol.state = i
            pol.refill(m)
            require(pol.state==j,'coalesced fill')
            j = pol.data['nodes'][j]['up']
        TOTAL['tie_and_refill_states'] += 1


def fails(f):
    try:
        f()
    except (TypeError,ValueError):
        TOTAL['rejected_controls'] += 1
        return
    raise AssertionError('negative control accepted')


def controls():
    def sample():
        return read(HOME/'data/b5-a5.json')
    for key,value in [('t','100'),('n',4),('up',1),('down',0),('t','10001/10000'),
                      ('P',[0]*5+[1]),('P',[0]*4+[-1,0]),('up',False)]:
        data = sample()
        data['nodes'][0][key] = value
        fails(lambda:Policy(data))
    data = sample()
    data['a'] = '499999/100000'
    fails(lambda:Policy(data))
    fails(lambda:physical_graph(data))
    data = sample()
    data['nodes'][0]['t'] = '10001/10000'
    fails(lambda:physical_graph(data))
    for path in sorted((HOME/'data').glob('*-D*.json')):
        d = read(path)
        bad = deepcopy(d)
        bad['field']['interval'] = [0,1]
        fails(lambda:Policy(bad))
        bad = deepcopy(d)
        bad['target']['polynomial'][0] += 1
        fails(lambda:Policy(bad))
        bad = deepcopy(d)
        bad['nodes'][0]['P'][0] = '-1/1000000000000000000000000000'
        fails(lambda:Policy(bad))
    pol = Policy(sample())
    for p in (0,15,1.25,True):
        fails(lambda:pol.offer(p))
    for m in (-1,Q(1),True):
        fails(lambda:pol.refill(m))
    t = demo()
    require(t==read(HOME/'trials/b2-D6.json'),'finite trial drift')
    print('trial',verify(t))
    t['tree']['accept'] = 'stop'
    fails(lambda:verify(t))
    t = demo()
    t['units'] = 0
    fails(lambda:verify(t))
    # ((X^2-2)(X-3)) on (1,2): zero testing must work without irreducibility.
    f = Root(dict(polynomial=[6,-2,-3,1],interval=[1,2]))
    x = f.gen
    require(x*x==2 and 1<x<2 and evaluate(f.p,x)==0,'reducible field')
    eps = Q(1,10**90)
    require(x*x-eps<2<x*x+eps,'small nonzero signs')
    near = Q(1414213562373095048801688724209698078569671875376948073176679737990732478462107038850387534,10**90)
    require(near<x<near+eps,'fine isolation')
    fails(lambda:Root(dict(polynomial=[6,-2,-3,1],interval=[-4,4])))
    fails(lambda:Root(dict(polynomial=[1,-2,1],interval=[0,2])))
    # Monic factors of degree at most two modulo 5.
    P = read(HOME/'data/b4-D6.json')['field']['polynomial']
    from itertools import product
    for k in range(1,3):
        for c in product(range(5),repeat=k):
            r = P.copy()
            for j in range(5,k-1,-1):
                for i,u in enumerate((*c,1)):
                    r[j-k+i] = (r[j-k+i]-r[j]*u)%5
            require(any(r),'unexpected small divisor')
            TOTAL['residue_divisors_excluded'] += 1


def main():
    rng = Random(5893512)
    for path in sorted((HOME/'data').glob('*.json')):
        data = read(path)
        # Physically delete the potential rows before the second check.
        bare = deepcopy(data)
        for node in bare['nodes']:
            del node['P']
        v,e,k = physical_graph(bare)
        pol = Policy(data)
        prefixes(pol)
        stress(pol,rng)
        TOTAL['machines'] += 1
        TOTAL['physical_vertices'] += v
        print(path.name,'reachable',v,'edges',e,'rounds',k,'PASS',flush=True)
    controls()
    proofs = HOME/'lean/Admission'
    require(emit(HOME/'data/b5-a5.json','fiveTable')==(proofs/'FiveTable.lean').read_text(),'rational table drift')
    require(emit_alg(HOME/'data/b4-D6.json')==(proofs/'QuinticTable.lean').read_text(),'quintic table drift')
    print('generated Lean declarations match both saved files')
    for k,v in sorted(TOTAL.items()):
        print(k,v)
    print('PASS')


if __name__=='__main__':
    main()
