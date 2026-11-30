"""Bound how many McKay blocks a single positive angular rim can split.

The projected rim is a strictly star-shaped polygon about the projected
pole line. Each edge spans a positive angular sector of width less than
pi in counterclockwise order. A valid rim meets an angular cut exactly
once, with the half-open convention at a vertex. Removing that edge gives
a path in the DAG ordered by projection angle. The DP records the exact
sets of patch-internal edges hit by such paths, collapsed to patch masks.
A possible mask is only a necessary condition for a Hamiltonian mesh.
"""

import json
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cmp_to_key, partial
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def subtract(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def projected(points, a, b):
    axis = subtract(points[b], points[a])
    unit = (0, 0, 1) if axis[0] or axis[1] else (1, 0, 0)
    horizontal = cross(axis, unit)
    vertical = cross(axis, horizontal)
    return [
        (dot(d, horizontal), dot(d, vertical))
        for d in (subtract(p, points[a]) for p in points)
    ]


def angle_cmp(a, b):
    a_half = a[1] < 0 or (a[1] == 0 and a[0] < 0)
    b_half = b[1] < 0 or (b[1] == 0 and b[0] < 0)
    if a_half != b_half:
        return 1 if a_half else -1
    sign = cross2(a, b)
    return (sign < 0) - (sign > 0)


def test_pair(pair, points, edges, signatures, block_count, shifts, goals):
    a, b = pair
    untouched = ((1 << block_count) - 1) & ~(signatures[a] | signatures[b])
    threshold = untouched.bit_count() - 2
    if threshold <= 0:
        return "allowed"
    coords = projected(points, a, b)
    order = sorted(
        (v for v in range(len(points)) if v not in pair),
        key=cmp_to_key(lambda u, v: angle_cmp(coords[u], coords[v])),
    )
    rank = {v: i for i, v in enumerate(order)}
    directed = [[] for _ in order]
    wraps = []
    union = 0
    for u, v, mask in edges:
        if u in pair or v in pair:
            continue
        sign = cross2(coords[u], coords[v])
        if sign == 0:
            continue
        if sign < 0:
            u, v = v, u
        i, j = rank[u], rank[v]
        mask &= untouched
        union |= mask
        if i < j:
            directed[i].append((j, mask))
        else:
            wraps.append((j, i, mask))
    if union.bit_count() < threshold:
        return "obstructed_by_union"

    # Bit m of reachable[i] represents a path hitting exactly patch mask m.
    good = goals[threshold]
    for start, end, initial in wraps:
        reachable = [0] * (end + 1)
        reachable[start] = 1 << initial
        for i in range(start, end):
            states = reachable[i]
            if not states:
                continue
            for j, mask in directed[i]:
                if j > end:
                    continue
                if mask:
                    advanced = states
                    for bit, low in shifts[mask]:
                        advanced = (advanced & (low << bit)) | ((advanced & low) << bit)
                    reachable[j] |= advanced
                else:
                    reachable[j] |= states
        if reachable[end] & good:
            return "allowed"
    return "obstructed_by_rim"


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fixture", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--pair", nargs=2, type=int)
    args = parser.parse_args()
    data = json.loads(args.fixture.read_text())
    points, facets, blocks = (data[key] for key in ("vertices", "facets", "blocks"))
    block_count = len(blocks)
    if block_count > 12:
        raise ValueError("bitset state space supports at most 12 blocks")
    signatures = [0] * len(points)
    owners = {}
    for index, block in enumerate(blocks):
        for f in block:
            face = tuple(sorted(f))
            if face in owners:
                raise ValueError("expected disjoint block facets")
            owners[face] = 1 << index
            for vertex in f:
                signatures[vertex] |= 1 << index
    incident = defaultdict(list)
    for f in map(sorted, facets):
        for edge in combinations(f, 2):
            incident[edge].append(owners.get(tuple(f), 0))
    if any(len(values) != 2 for values in incident.values()):
        raise ValueError("expected a closed triangular boundary")
    edges = [(u, v, x & y) for (u, v), (x, y) in incident.items()]
    states = range(1 << block_count)
    goals = [
        sum(1 << mask for mask in states if mask.bit_count() >= threshold)
        for threshold in range(block_count + 1)
    ]
    low_bits = [
        sum(1 << mask for mask in states if not mask & (1 << i))
        for i in range(block_count)
    ]
    shifts = [
        [(1 << i, low) for i, low in enumerate(low_bits) if mask & (1 << i)]
        for mask in states
    ]
    candidates = (
        [tuple(sorted(args.pair))]
        if args.pair
        else [
            pair for pair in combinations(range(len(points)), 2) if pair not in incident
        ]
    )
    if any(
        a == b or (a, b) in incident or a < 0 or b >= len(points) for a, b in candidates
    ):
        raise ValueError("expected distinct nonadjacent poles")
    test = partial(
        test_pair,
        points=points,
        edges=edges,
        signatures=signatures,
        block_count=block_count,
        shifts=shifts,
        goals=goals,
    )
    if args.jobs == 1:
        counts = Counter(map(test, candidates))
    else:
        with Pool(args.jobs) as pool:
            counts = Counter(pool.imap_unordered(test, candidates, chunksize=16))
    print(json.dumps({"pole_pairs": len(candidates), **counts}, sort_keys=True))


if __name__ == "__main__":
    main()
