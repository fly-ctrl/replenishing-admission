"""Standalone positive checker and exact policy player. Python 3.10+, no SMT."""
from __future__ import annotations
from fractions import Fraction as Q
from collections import deque
from pathlib import Path
import json

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def rat(x):
    require(type(x) is int or type(x) is str or isinstance(x,Q),'integer or rational string expected')
    return Q(x)

def get(data, number=rat):
    B, a, D = data['B'], number(data['a']), number(data['D'])
    require(type(B) is int and B>0 and a>=1 and D>=1, 'invalid game')
    return B,a,D

def link(row, step, t, a, B):
    if step=='up':
        return (row[0],)+tuple(row[:B])
    return tuple(min(row[x]+a*t,row[x+1]+(a-1)*t) for x in range(B))+(row[B]+a*t,)

def read(path):
    return json.loads(Path(path).read_text())

def save(path, data):
    Path(path).write_text(json.dumps(data, default=str, indent=1, sort_keys=True)+'\n')

class Policy:
    """Run a checked table. Deposits may be coalesced on input."""
    def __init__(self, data):
        self.data=data
        if 'field' in data:
            from algebra import Root
            self.number = Root(data['field'])
        else:
            self.number = rat
        B,a,D=self.B,self.a,self.D=get(data,self.number)
        if 'target' in data:
            target=data['target']
            if 'rational' in target:
                require(a==rat(target['rational']),'factor mismatch')
            else:
                from algebra import Root, evaluate
                ref=Root(target)
                require(ref.l<a<ref.r and evaluate(ref.p,a)==0,'factor root mismatch')
        nodes=data['nodes']
        require(type(nodes) is list and nodes and ((len(nodes)-1)//(B+1)).bit_length()<=4*B*B+B+1,'table size')
        N=len(nodes)
        self.values=[]
        for i,d in enumerate(nodes):
            require(type(d) is dict and type(d.get('P')) in (tuple,list),f'row encoding {i}')
            n,t,row=d['n'],self.number(d['t']),tuple(map(self.number,d['P']))
            require(type(n) is int and 0<=n<=B and 1<=t<=D,f'label {i}')
            require(len(row)==B+1 and row[0]>=0 and all(u<=v for u,v in zip(row,row[1:])),f'row {i}')
            if not n or t>1:
                p=D if not n else t
                require(all(v-u>=p for u,v in zip(row,row[1:])),f'refusal {i}')
            self.values.append((n,t,row))
        for i,(n,t,r) in enumerate(self.values):
            u=nodes[i]['up']
            require(type(u) is int and 0<=u<N,f'up index {i}')
            m,_,s=self.values[u]
            require(m==min(n+1,B),f'up stock {i}')
            require(all(s[min(x+1,B)]<=v for x,v in enumerate(r)),f'up potential {i}')
            if n:
                j=nodes[i]['down']
                require(type(j) is int and 0<=j<N,f'down index {i}')
                m,_,s=self.values[j]
                require(m==n-1,f'down stock {i}')
                for x,v in enumerate(r):
                    require(s[x]<=v+a*t,f'offline waits {i} {x}')
                    require(not x or s[x-1]<=v+(a-1)*t,f'both accept {i} {x}')
            else:
                require(nodes[i].get('down') is None,f'overspend {i}')
        n,_,r=self.values[0]
        require(n==B and r[B]==0,'initial row')
        require(len(self.reachable())==N,'unreachable states')
        self.state=0
        self.gain=Q(0)
    def reachable(self):
        nodes=self.data['nodes']
        seen=set()
        todo=deque([0])
        while todo:
            i=todo.popleft()
            if i in seen: continue
            seen.add(i)
            d=nodes[i]
            todo.append(d['up'])
            if d['n']: todo.append(d['down'])
        return seen
    @property
    def stock(self):
        return self.values[self.state][0]
    def transition(self,i,p):
        """Pure decision. For an event stream the state index alone suffices."""
        p=self.number(p)
        require(1<=p<=self.D,'outside the price interval')
        n,t,_=self.values[i]
        if not n or p<t: return False,i
        return True,self.data['nodes'][i]['down']
    def offer(self,p):
        p=self.number(p)
        buy,self.state=self.transition(self.state,p)
        if buy: self.gain+=p  # for diagnostics only
        return buy
    def refill(self,m=1):
        require(type(m) is int and m>=0,'refill count')
        nodes=self.data['nodes']
        # Follow the actual transitions, including any surplus proposals at full stock.
        seen={}
        while m:
            if self.state in seen:
                m%=seen[self.state]-m
                if not m: break
                seen.clear()
            seen[self.state]=m
            self.state=nodes[self.state]['up']
            m-=1

if __name__=='__main__':
    import sys
    for path in sys.argv[1:]:
        pol=Policy(read(path))
        print(path,'B',pol.B,'a',pol.a,'D',pol.D,'states',len(pol.values),'PASS')
