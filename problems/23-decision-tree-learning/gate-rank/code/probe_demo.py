"""Exact replay data for the two-path illustration in the bounded-occurrence paper.

Run with Python 3.10+. Each JSON line describes one fixed local strategy
at one limit. The two highlighted words have both candidate pairs on.
No minimization or discovery is claimed in this illustration.
"""
from collections import Counter

import bounded
import guards
import slot_search as ss
from trees import demand
from verify_commitments import build
from verify_pair_votes import emit


def experiment(width, pair, depth):
    names, rows, slots = build(width)
    rev = {i: name for name, i in names.items()}
    full = width == bounded.width_limit(2)
    game = bounded.Game(rows, slots, 1, depth, 1024, 32, 4,
                        width=None if full else width)
    checks = []
    for block in 'AB':
        trigger = names[block+'x']
        tests = tuple(v for v in game.start.rows if v & trigger)
        demand(len(tests) == 1 and not trigger & game.simple, 'wrong trigger')
        checks.append(('batch', trigger, 1, tests))

    def task(probe):
        if probe(names['Az'], 1) or probe(names['Bz'], 1):
            return game.direct(probe)
        for check in checks:
            game.reply(check, probe)
        if probe(names[pair+'1'], 1) and probe(names[pair+'b1'], 1):
            return 1
        return game.direct(probe)

    plan = guards.explicit(task, depth, Counter())
    counts = guards.profile(plan)
    leaves = Counter()
    units = Counter()
    # Check an entire leaf at once by evaluating the two extreme completions.
    def visit(node, known, ones):
        if isinstance(node, ss.Action):
            i = node.source
            demand(i in rev and not known & i, 'illegal fresh bit')
            visit(node.left, known | i, ones)
            visit(node.right, known | i, ones | i)
            return
        d = known.bit_count()
        b = 2 if node is None else node
        demand(d <= depth and (b != 2 or d == depth), 'cutoff')
        if b != 2:
            for word in (ones, ones | (sum(slots) ^ known)):
                demand(b == any(word & v == v for v in rows), 'wrong rectangle')
        leaves[b, d] += 1
        units[b] += 1 << (10-d)

    visit(plan.root, 0, 0)
    demand(counts == leaves and sum(units.values()) == 1024, 'mass')

    paths, states = [], []
    for early in 'AB':
        late = 'A' if early == 'B' else 'B'
        word = sum(names[n] for n in ('Ax','Bx','A1','B1','Ab1','Bb1',late+'0'))
        node, raw, seen, state = plan.root, [], {}, game.start

        def read(i, guess):
            if i not in seen:
                seen[i] = int(bool(i & word))
            return seen[i]

        for block in 'AB':
            i = names[block+'z']
            demand(read(i, 1) == 0, 'first zero')
            state = game.advance(state, i, 0)
            demand(game.scan(state) is None, 'extra scan')
            state = game.release(state)
        for check in checks:
            reply = game.reply(check, read)
            targets = game.trigger(state, *check[1:])
            state = next(p for k, _, p in targets if k == reply)
            if state.level:
                demand(game.scan(state) is None, 'extra scan')
                state = game.release(state)
        states.append(state)
        demand(len(seen) == 8 and state.earned == 4, 'shared question')
        demand(names[late+'1'] in seen and names[early+'1'] not in seen, 'wrong cache')
        demand(task(read) == 1 and len(seen) == 9 + (early == pair), 'continued label')
        while isinstance(node, ss.Action):
            i = node.source
            raw.append([rev[i], int(bool(i & word))])
            node = node.right if word & i else node.left
        expected = [[rev[i], b] for i, b in seen.items()][:depth]
        demand(raw == expected and node == (1 if len(seen) <= depth else None), 'trace')
        paths.append(dict(early=early, saved=late, raw=raw, answer=node))
    demand(states[0] == states[1], 'logical boards differ')
    emit(width=width, bits=len(names), initial=len(rows), left=len(states[0].rows),
         pair=pair, limit=depth, paths=paths, leaves=sum(leaves.values()),
         units=[units[j] for j in range(3)])


if __name__ == '__main__':
    for width in (4, bounded.width_limit(2)):
        for pair in 'AB':
            for depth in range(8, 11):
                experiment(width, pair, depth)
