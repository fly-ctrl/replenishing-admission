"""Play a checked policy as a pure state transition with no retained income.

Run: python3 -B code/play.py data/b5-a5.json 1 1 2 4 fill 1
A price is a positive rational or a JSON array in ascending powers of the
named root. With no events on the command line, read one event per input line.
Each 'fill' denotes one public refill, even if the store is full.
"""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Optional
import argparse
import json
import sys

from algebra import Root
from certificate import Policy, rat, read, require


@dataclass(frozen=True)
class Action:
    stock: int
    cut: tuple
    refill: int
    purchase: Optional[int]


@dataclass(frozen=True)
class Program:
    span: Fraction
    polynomial: tuple
    interval: tuple
    actions: tuple[Action, ...]

    @classmethod
    def load(cls, path):
        data = read(path)
        checked = Policy(data)
        field = data.get('field', {})
        actions = tuple(Action(n, tuple(cut.vec) if field else (cut,),
                               row['up'], row.get('down'))
                        for (n, cut, _), row in zip(checked.values, data['nodes'], strict=True))
        # All distributed games have rational spans.
        return cls(rat(data['D']), tuple(field.get('polynomial', ())),
                   tuple(field.get('interval', ())), actions)

    def step(self, state, event):
        """Return (output, new state). Only the index crosses event boundaries."""
        require(type(state) is int and 0 <= state < len(self.actions), 'bad state')
        action = self.actions[state]
        if event == 'fill':
            return 'fill', action.refill
        if self.polynomial:
            # No refinement cache, history or diagnostic sum persists.
            field = Root(dict(polynomial=self.polynomial, interval=self.interval))
            price, threshold = field(event), field(action.cut)
        else:
            price, threshold = rat(event), action.cut[0]
        require(1 <= price <= self.span, 'price outside interval')
        if action.stock and price >= threshold:
            return 'take', action.purchase
        return 'pass', state


def parse(token):
    token = token.strip()
    return json.loads(token) if token.startswith('[') else token


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('path', type=Path)
    parser.add_argument('events', nargs='*')
    args = parser.parse_args()
    try:
        program = Program.load(args.path)
        state = 0
        print('decision state stock', flush=True)
        for token in (args.events or sys.stdin):
            decision, state = program.step(state, parse(token))
            print(decision, state, program.actions[state].stock, flush=True)
    except (ValueError, TypeError, ZeroDivisionError, KeyError, OSError) as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
