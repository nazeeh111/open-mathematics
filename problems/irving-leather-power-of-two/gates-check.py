#!/usr/bin/env python3
"""Replay the small gate exclusions, without recursion on the visited states.

States use absolute pairs. Complete cycles and perfect matchings on a subset
are formed before the no-return check. Equal states carry multiplicities.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


@cache
def pairings(men):
    if not men:
        return ((),)
    x = men[0]
    return tuple(((x, y),) + pairs for y in men[1:]
                 for pairs in pairings(tuple(z for z in men[1:] if z != y)))


@cache
def interiors(men, left):
    return tuple((p, p[1:]+p[:1])
                 for k in range(2, min(left, len(men))+1)
                 for p in permutations(men, k) if p[0] == min(p))


def move(w, old, src, dst):
    new = 0
    for i, j in zip(src, dst):
        new |= 1 << (8*i+w[j])
    if old & new:
        return None
    result = list(w)
    for i, j in zip(src, dst):
        result[i] = w[j]
    return tuple(result), old | new


def check(s, a, b):
    goal = s*(s-1)-1
    choices = [t for d in range(2, s+1) for t in combinations(range(s), d)]
    begin = ((0, 1),)*a + ((2, 3),)*b
    w = tuple(range(2*s))
    old = sum(1 << (8*i+j) for i in w for j in w if i//2 == j//2)
    slots = tuple(zip(w[::2], w[1::2]))
    states = Counter({(slots, w, old, 4, ()): 1})
    visits = 0
    levels = [1]
    for depth in range(goal):
        later = Counter()
        for (slots, w, past, credit, last), m in states.items():
            for cut in choices:
                r = credit-2*(len(cut)-2)
                if r < 0:
                    continue
                if s == 4:
                    if depth < len(begin):
                        if cut != begin[depth]:
                            continue
                    elif depth == len(begin):
                        if cut[0] >= 2 or cut[-1] < 2:
                            continue
                    elif set(cut).isdisjoint(last):
                        continue
                men = tuple(sorted(i for j in cut for i in slots[j]))
                queue = [(w, past, r)]
                for assign, seen, left in queue:
                    visits += m
                    for src, dst in interiors(men, left):
                        q = move(assign, seen, src, dst)
                        if q is not None:
                            queue.append((*q, left-len(src)))
                    for pairs in pairings(men):
                        src = sum(pairs, ())
                        dst = sum((p[::-1] for p in pairs), ())
                        q = move(assign, seen, src, dst)
                        if q is not None:
                            new = list(slots)
                            for j, pair in zip(cut, pairs):
                                new[j] = pair
                            later[(tuple(new), *q, left, cut)] += m
        levels.append(sum(later.values()))
        states = later
    # With two double blocks even the penultimate level is empty.
    assert levels[-3] and not levels[-1]
    return [s, a, b, goal, visits, *levels]


def polynomial():
    def mul(a, b):
        c = [0]*(len(a)+len(b)-1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i+j] += x*y
        return c

    a, b = [1], [1, 1]
    for _ in range(3):
        q = mul(a, a)
        r = mul(q, q)
        s = mul(b, b)
        a, b = b, [3*x-2*y for x, y in zip(s, r+[0]*(len(s)-len(r)))]
    return b


def main():
    root = Path(__file__).resolve().parent
    lines = (root/"gates-local.txt").read_text().splitlines()
    assert len(lines) == 6 and lines[-1] == 'all local tests passed'
    cases = [(3, 0, 0), *product([4], [1, 2], [1, 2])]
    for args, row in zip(cases, lines):
        raw = check(*args)
        assert [int(i) for i in row.split() if i.isdigit()] == raw, args
        print('verified', *args, 'visits', raw[4], 'last levels', *raw[-3:], flush=True)
    p = polynomial()
    row = (root/"rounds-check.txt").read_text().splitlines()[2].split()[2:]
    assert p == list(map(int, row)) and p[-1] == 1713 and sum(p) == 195472
    print('XOR', *p, 'total', sum(p))


if __name__ == '__main__':
    main()
