"""Rectangular blocks in paired lists of monotone certificates.

Each sign is represented by its favorable positions, stored as an integer
mask. A public pair (negative rows, positive rows) imposes constraints on
two unions of subcubes, which need not yet cover the cube.
"""
from itertools import combinations

from incidence import shrink
from trees import bits, demand


def union(rows):
    above = 0
    for row in rows:
        above |= row
    return above


def lists(rows):
    return tuple(tuple(sorted(set(side))) for side in rows)


def inside(pair, group):
    return lists((p & group for p in side if p & group) for side in pair)


def quotient(pair, blocks):
    """One formal position per nonempty block, named by its lowest bit."""
    blocks = tuple(blocks)
    return lists((sum(m & -m for m in blocks if m & p) for p in side) for side in pair)


class Missing(Exception):
    """A point of the original cube with a label missing from the lists."""


def add(pair, full, ask, b, x, size):
    demand(ask(x) == b, 'incorrect sign')
    row = shrink(x, ask) if b else shrink(full ^ x, lambda z: 1-ask(full ^ z))
    demand(row not in pair[b] and sum(map(len, pair)) < size, 'prime or leaf promise')
    pair[b].add(row)


def close(pair, full, ask, size):
    """For every entry i of a row, witness its necessity by an opposite row."""
    todo = [(b, p) for b in (0, 1) for p in sorted(pair[b])]
    while todo:
        b, p = todo.pop()
        for i in bits(p):
            if any(p & q == i for q in pair[1-b]):
                continue
            x = (p ^ i) ^ (0 if b else full)
            q = shrink(x, ask) if not b else shrink(full ^ x, lambda z: 1-ask(full ^ z))
            demand(p & q == i and sum(map(len, pair)) < size, 'witness or leaf promise')
            pair[1-b].add(q)
            todo.append((1-b, q))
    active = union(pair[1])
    demand(active == union(pair[0]), 'different supports')
    # Force all unused positions to zero. Positive rows are unchanged,
    # but a negative row could lose minimality on that face.
    for p in sorted(pair[0]):
        for i in bits(p):
            word = active ^ p ^ i
            if not ask(word):
                raise Missing(0, word)
    return active


def missing_mix(pair, area):
    for b, side in enumerate(pair):
        known = set(side)
        inside_row, outside_row = {}, {}
        for p in side:
            if p & area:
                inside_row[p & area] = p
                outside_row[p & ~area] = p
        for a, p in inside_row.items():
            for e, q in outside_row.items():
                if a | e not in known:
                    return b, p, q
    return None


def distinction(area, p, q, test):
    """Two active sections and a distinguishing point, or a new minimal row.

    Coordinates are in the orientation where the desired sign is 1.
    """
    a, b = p & area, q & area
    e = q & ~area
    if not test(a | e):
        return p & ~area, e, a
    for i in bits(a):
        if test(a ^ i | e):
            return p & ~area, e, a ^ i
    for j in bits(e):
        if test((a | e) ^ j):
            return e, e ^ j, b
    return None


def enlarge(area, x, y, u, test):
    """Forced enlargement, following the substitution paper's section test."""
    target = test(x | u)
    demand(target != test(y | u), 'missing distinction')
    while True:
        for i in bits(x ^ y):
            z = y ^ i
            if not test(z) and test(z | area):
                if test(z | u) == target:
                    return i
                y = z
                break
        else:
            break
    # No active single move. Right goes 0 -> 1, down goes 1 -> 0.
    right, down = x & ~y, y & ~x
    demand(right and down, 'one-sided inactive move')
    mask, i = min(((sum(j for j in bits(down) if test(y ^ i ^ j)), i)
                   for i in bits(right)), key=lambda item: (item[0].bit_count(), item[1]))
    return (mask & -mask) if mask else i


def closures(pair, active, ask=None):
    """With ask, stay inside every actual containing module or find a prime.

    Without ask, compute the least common block for each seed in the lists.
    """
    ans = {}
    for i, j in combinations(bits(active), 2):
        area = i | j
        while True:
            bad = missing_mix(pair, area)
            if bad is None:
                break
            b, p, q = bad
            if ask is None:
                test = lambda z: int(any(z & t == t for t in pair[b]))
            elif b:
                test = ask
            else:
                test = lambda z: 1-ask(active ^ z)
            diff = distinction(area, p, q, test)
            if diff is None:
                demand(ask is not None, 'inconsistent endpoint')
                mix = (p & area) | (q & ~area)
                raise Missing(b, mix if b else active ^ mix)
            fresh = enlarge(area, *diff, test)
            demand(fresh & (active ^ area) == fresh, 'forced outside support')
            area |= fresh
        ans[i | j] = area
    return ans


def overlap(a, b):
    return bool(a & b and a & ~b and b & ~a)


def hierarchy(pair, active):
    """Map each strong block to its ordered children and complete/prime type."""
    least = closures(pair, active)
    all_pairs = sorted(set(least.values()))
    strong = set(bits(active)) | {active}
    for area in all_pairs:
        while True:
            crossing = next((m for m in all_pairs if overlap(area, m)), None)
            if crossing is None:
                strong.add(area)
                break
            area |= crossing
    order = sorted(strong, key=lambda m: (m.bit_count(), m))
    tree = {v: [] for v in order}
    for v in order[:-1]:
        parent = next(u for u in order if v != u and not v & ~u)
        tree[parent].append(v)
    for v, children in tree.items():
        complete = False
        if children:
            demand(len(children) >= 2 and union(children) == v, 'strong partition')
            i, j = (m & -m for m in children[:2])
            complete = len(children) == 2 or least[i | j] != v
        tree[v] = tuple(children), complete
    return tree
