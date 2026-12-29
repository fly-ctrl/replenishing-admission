"""Test the one-index player, the introductory example and negative controls."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys

from certificate import Policy, read, require
from play import Program
from reverse import verify

HOME = Path(__file__).resolve().parents[1]
STATS = Counter()


def rejects(action, message=''):
    try:
        action()
    except (TypeError, ValueError, ArithmeticError) as e:
        require(message in str(e), f'wrong failure: {e}')
        STATS['adverse tests'] += 1
        return
    raise ValueError('negative control accepted')


def perturb(t, delta):
    if isinstance(t, list):
        return [str(Q(t[0])+delta), *t[1:]]
    return str(Q(t)+delta)


def one_policy(path):
    raw = read(path)
    program = Program.load(path)
    p = Policy(raw)
    image = hash(program)
    e = Q(1, 10**24)
    for i, node in enumerate(raw['nodes']):
        STATS['states'] += 1
        require(program.step(i, 'fill') == ('fill', node['up']), 'fill')
        require(program.actions[i].stock == node['n'], 'stock')
        t = node['t']
        for j,event in enumerate([1, raw['D'], t, perturb(t,e), perturb(t,-e)]):
            if not 1 <= p.number(event) <= p.D:
                rejects(lambda: program.step(i, event))
                continue
            buy, target = p.transition(i, event)
            result = program.step(i, event)
            require(result == ('take' if buy else 'pass', target), 'transition disagreement')
            if j == 2:
                require(buy == bool(node['n']), 'threshold equality')
                STATS['ties'] += 1
            STATS['legal offers'] += 1
    require(hash(program) == image, 'read-only program changed')
    for state,event in [(False,1),(-1,1),(len(p.values),1),(0,0),(0,True),(0,1.25),(0,'1/0')]:
        rejects(lambda: program.step(state, event))
    bare = deepcopy(raw)
    for node in bare['nodes']:
        del node['P']
    verify(bare)
    bad = deepcopy(bare)
    bad['nodes'][0]['up'] = True
    rejects(lambda: verify(bad), 'fill')
    bad = deepcopy(bare)
    bad['nodes'][0]['t'] = '10001/10000'
    rejects(lambda: verify(bad), 'positive prefix')
    if 'field' in bare:
        bad = deepcopy(bare)
        bad['a'] = '01'
        rejects(lambda: verify(bad), 'named factor')
        bad = deepcopy(bare)
        bad['field']['interval'] = bad['target']['interval'] = '34'
        rejects(lambda: verify(bad), 'field encoding')
    else:
        bad = dict(bare, target={'rational':'100'})
        rejects(lambda: verify(bad), 'target mismatch')
    STATS['policies'] += 1


def examples():
    path = HOME/'data/b2-D5.json'
    p = Program.load(path)
    def play(events):
        i = 0
        for e in events:
            decision, i = p.step(i, e)
        return decision, i
    require(play([1,'3/2']) == ('pass',1) and play([1,2,'fill','3/2']) == ('take',2),
            'two histories')
    probe = subprocess.run([sys.executable,'-B',str(HOME/'code/play.py'),str(path)],
                           input='1\n2\nfill\n3/2\n',text=True,capture_output=True,check=True)
    require(probe.stdout.splitlines() == ['decision state stock','take 1 1','take 2 0',
                                         'fill 3 1','take 2 0'], 'stream interface')
    simple = dict(B=2, D=5, a=4, nodes=[
        dict(n=2, t=1, up=0, down=1, P=[0,0,0]),
        dict(n=1, t=2, up=0, down=2, P=[0,2,4]),
        dict(n=0, t=5, up=1, P=[2,7,12])])
    Policy(simple)
    verify(simple)
    # Reaching state 2 first costs at least 99. One can then repeatedly
    # refuse just below 2 and refill. No short prefix offsets the initial cost.
    trap = dict(B=1,D=2,a=100,nodes=[
        dict(n=1,t=1,up=0,down=1),dict(n=0,t=2,up=2),dict(n=1,t=2,up=2,down=1)])
    rejects(lambda: verify(trap), 'positive cycle')
    trap['nodes'][2]['t'] = 1
    verify(trap)
    bad = read(HOME/'data/b5-a5.json')
    bad['a'] = '499999/100000'
    rejects(lambda: verify(bad))
    bad = read(HOME/'data/b4-D6.json')
    bad['nodes'][0]['P'] = '00000'
    rejects(lambda: Policy(bad), 'row encoding')
    print('Both paper examples, streaming input, positive cycle and control PASS')


if __name__ == '__main__':
    for f in sorted((HOME/'data').glob('*.json')):
        one_policy(f)
    examples()
    require(STATS['states'] == STATS['ties'] == 71 and STATS['policies'] == 7,
            'incomplete suite')
    print(dict(sorted(STATS.items())), 'PASS')
