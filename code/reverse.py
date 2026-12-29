"""Independently check the supplied real-price policies by backward induction.

Use only the Python standard library. No certificate rows, synthesis routines,
or project arithmetic modules are consulted. A nonlinear factor is represented
by itself as generator. For the supplied polynomials the shift at the lower
endpoint proves strict increase. Unresolved signs cause failure, never a pass.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import argparse

HOME = Path(__file__).resolve().parents[1]


def need(cond, problem):
    if not cond:
        raise ValueError(problem)


def q(value):
    need(type(value) in (int, str), 'expected an exact rational')
    return Fraction(value)


class Arithmetic:
    """Fixed-length coefficient vectors in ascending order. Roots are positive."""
    def __init__(self, raw):
        if 'field' in raw:
            desc = raw['field']
            need(type(desc) is dict and type(desc.get('polynomial')) is list
                 and type(desc.get('interval')) is list, 'field encoding')
            need(raw.get('target') == desc and type(raw['a']) is list
                 and list(map(q, raw['a'])) == [0, 1],
                 'this checker expects a named factor as generator')
            f = tuple(map(q, desc['polynomial']))
            left, right = map(q, desc['interval'])
            need(len(f) >= 3 and f[-1] > 0 and 1 <= left < right, 'field')
            shifted = [sum(f[i] * comb(i, j) * left**(i-j)
                           for i in range(j, len(f))) for j in range(len(f))]
            need(shifted[0] < 0 and all(c >= 0 for c in shifted[1:]),
                 'not increasing by the shift test')
            need(sum(c*(right-left)**i for i, c in enumerate(shifted)) > 0,
                 'root not bracketed')
            # A narrow *rational* enclosure. A zero vector is exact. Any
            # other sign must separate on this interval or be reported.
            for _ in range(160):
                mid = (left+right)/2
                if sum(c*mid**i for i, c in enumerate(f)) < 0:
                    left = mid
                else:
                    right = mid
        else:
            a = q(raw['a'])
            need(a >= 1, 'factor')
            if 'target' in raw:
                need(type(raw['target']) is dict and q(raw['target'].get('rational')) == a,
                     'rational target mismatch')
            f = (-a, Fraction(1))
            left = right = a
        self.n = len(f)-1
        self.relation = tuple(-c/f[-1] for c in f[:-1])
        self.zero = (Fraction(),)*self.n
        self.low = tuple(left**i for i in range(self.n))
        self.high = tuple(right**i for i in range(self.n))

    def value(self, data):
        v = tuple(map(q, data if type(data) is list else [data]))
        need(len(v) <= self.n, 'unreduced value')
        return v + self.zero[len(v):]

    def times_factor(self, v):
        return tuple(a+b*v[-1] for a, b in zip((0,)+v[:-1], self.relation, strict=True))

    @lru_cache(maxsize=16384)
    def sign(self, v):
        if v == self.zero:
            return 0
        endpoints = [(c*l, c*h) for c, l, h in zip(v, self.low, self.high, strict=True)]
        if sum(min(p) for p in endpoints) > 0:
            return 1
        if sum(max(p) for p in endpoints) < 0:
            return -1
        raise ArithmeticError('sign unresolved by enclosure')


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def minus(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def verify(d):
    """Maximum suffix loss from each reachable (controller, comparator) pair."""
    F = Arithmetic(d)
    cap, nodes = d['B'], d['nodes']
    need(type(cap) is int and cap >= 1 and type(nodes) is list and nodes, 'game')
    one, top = F.value(1), F.value(d['D'])
    need(F.sign(minus(top, one)) >= 0, 'span')
    need(nodes[0]['n'] == cap, 'initial stock')
    transitions = []
    for node in nodes:
        n, cut, up, down = node['n'], F.value(node['t']), node['up'], node.get('down')
        need(type(n) is int and 0 <= n <= cap, 'stock')
        need(F.sign(minus(cut, one)) >= 0 and F.sign(minus(top, cut)) >= 0, 'cut')
        need(type(up) is int and 0 <= up < len(nodes) and
             nodes[up]['n'] == min(cap, n+1), 'fill')
        need((n == 0 and down is None) or (n > 0 and type(down) is int and
             0 <= down < len(nodes) and nodes[down]['n'] == n-1), 'take')
        transitions.append((n, cut, up, down))
    # Build only actual product vertices. Each weight is a supremum over
    # one action interval. Waiting on a refusal gives an irrelevant zero loop.
    start = (0, cap)
    todo, outgoing = [start], {}
    while todo:
        state = i, x = todo.pop()
        if state in outgoing:
            continue
        n, t, up, down = transitions[i]
        edges = outgoing[state] = [((up, min(cap, x+1)), F.zero)]
        if n:
            debit = F.times_factor(t)
            edges.append(((down, x), minus(F.zero, debit)))
            if x:
                edges.append(((down, x-1), minus(t, debit)))
        if x and (not n or F.sign(minus(t, one)) > 0):
            edges.append(((i, x-1), t if n else top))
        todo.extend(dest for dest, _ in edges)
    need(len({s for s, _ in outgoing}) == len(nodes), 'unused state')
    # The empty suffix is legal everywhere. Iteration k optimizes over all
    # continuations of length <= k. Strict improvement at k = |V| requires
    # a positive cycle, reachable by construction.
    score = dict.fromkeys(outgoing, F.zero)
    for k in range(1, len(outgoing)+1):
        new = score.copy()
        for src, edges in outgoing.items():
            for end, w in edges:
                candidate = plus(w, score[end])
                if F.sign(minus(candidate, new[src])) > 0:
                    new[src] = candidate
        need(new[start] == F.zero, 'positive prefix loss')
        if new == score:
            return len(nodes), len(outgoing), k
        score = new
    raise ValueError('reachable positive cycle')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', nargs='*', type=Path)
    args = parser.parse_args()
    files = args.files or sorted((HOME/'data').glob('*.json'))
    if not files:
        parser.error('no data')
    for path in files:
        try:
            raw = json.loads(path.read_text())
            for node in raw['nodes']:
                node.pop('P', None)
            m, count, passes = verify(raw)
        except (ArithmeticError, ValueError, KeyError, TypeError, OSError, AttributeError) as exc:
            parser.error(f'{path.name}: {exc}')
        print(path.name, 'states', m, 'reachable', count, 'backward passes', passes, 'PASS')
