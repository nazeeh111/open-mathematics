"""Independent checks from the digits of boards printed by Uljaj's supplement.

Run with Python 3.12 and the directory containing the pinned rolling-die-np
checkout as described in README.md. The supplement supplies the boards.
This file supplies the die model, local search, component and closure checks.
"""

import argparse
from collections import Counter, deque
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

A = (1, 2, 3)  # top, east, south
DIRECTIONS = "ESWN"


def roll(p, d):
    t, e, s = p
    return ((7 - e, t, s), (7 - s, e, t), (e, 7 - t, s), (s, e, 7 - t))[d]


def background(y, x):
    p = A
    for _ in range(x % 4):
        p = roll(p, 0)
    for _ in range(y % 4):
        p = roll(p, 1)
    return p


def make_table():
    poses = [A]
    table = {}
    for p in poses:
        for d in range(4):
            q = roll(p, d)
            if q not in poses:
                poses.append(q)
            key = p[0], d, q[0]
            assert key not in table and q[0] != p[0] and roll(q, d ^ 2) == p
            table[key] = p
    assert len(poses) == 24 and len(table) == 96
    return table


POSE = make_table()


@cache
def options(t, around):
    # A used edge fixes both endpoint poses. Available edge pairs at a
    # square must demand the same pose there, even for a closing edge.
    states = {d: POSE[t, d, k] for d, k in enumerate(around) if (t, d, k) in POSE}
    pairs = tuple((1 << a) | (1 << b) for a, b in combinations(states, 2)
                  if states[a] == states[b])
    return pairs, tuple(1 << a for a in states)


def covers(rows, cycle):
    """All locally valid edge sets, including every disconnected possibility."""
    h, w = len(rows), len(rows[0])
    assert all(len(row) == w and all(1 <= t <= 6 for t in row) for row in rows)
    domains, ends, neighbors = [], [], []
    for y, row in enumerate(rows):
        for x, t in enumerate(row):
            around = [(y, x+1), (y+1, x), (y, x-1), (y-1, x)]
            adj = [(d, v*w+u) for d, (v, u) in enumerate(around)
                   if 0 <= v < h and 0 <= u < w]
            labels = [0]*4
            for d, j in adj:
                labels[d] = rows[j//w][j%w]
            pairs, singles = options(t, tuple(labels))
            if not pairs:
                ends.append(y*w+x)
            domains.append(pairs if cycle or pairs else singles)
            neighbors.append(adj)

    # On the path inputs two cells cannot have degree two, so every other
    # cell must. No edge, port or pose in either cap is assumed.
    if not cycle:
        assert ends == [0, 1]
    if not all(domains):
        return

    def search(dom, pending):
        queue = deque(pending)
        while queue:
            i = queue.popleft()
            for d, j in neighbors[i]:
                used = {bool(m & (1 << d)) for m in dom[i]}
                if len(used) == 2:
                    continue
                back = 1 << (d ^ 2)
                keep = tuple(m for m in dom[j] if bool(m & back) in used)
                if not keep:
                    return
                if keep != dom[j]:
                    dom[j] = keep
                    queue.append(j)
        i = next((i for i, ds in enumerate(dom) if len(ds) > 1), None)
        if i is None:
            yield bytes(ds[0] for ds in dom)
            return
        for m in dom[i]:
            child = dom.copy()
            child[i] = (m,)
            yield from search(child, [i])

    yield from search(domains, range(h*w))


def trace(rows, edges, cycle, cap=0):
    """Roll through every component. Only printer boards have a known cap."""
    w = len(rows[0])
    digits = bytes(t for row in rows for t in row)
    delta = (1, w, -1, -w)
    seen = bytearray(len(edges))
    count = 0
    for start, mask in enumerate(edges):
        if seen[start]:
            continue
        count += 1
        d = (mask & -mask).bit_length()-1
        p = initial = POSE[digits[start], d, digits[start+delta[d]]]
        i, incoming = start, 0
        while not seen[i]:
            seen[i] = 1
            assert p[0] == digits[i] and edges[i] & incoming == incoming
            y, x = divmod(i, w)
            if y == cap-1:
                assert p == background(y, x) and edges[i] == 0b1010
            if cycle and y < cap:
                assert p == background(y, x)
                assert edges[i] == (0b1010 if y else (0b0110 if x % 2 else 0b0011))
            forward = edges[i] ^ incoming
            if not forward:
                assert not cycle and start == 0 and i == 1
                break
            d = (forward & -forward).bit_length()-1
            p = roll(p, d)
            incoming = 1 << (d ^ 2)
            i += delta[d]
        else:
            assert i == start and p == initial and edges[i] & incoming
    return count


def restored(rows):
    w = len(rows[0])
    return [[background(y, x)[0] for x in range(w)] for y in range(10)] + rows[10:]


def compare(name, rows, expected):
    w = len(rows[0])
    # Match two covers by every edge outside the left 12 by 6 block.
    # The north edges of row 12 retain all six attachments.
    def collect(board, cycle):
        result = {}
        for edges in covers(board, cycle):
            key = b"".join(edges[y*w+6:(y+1)*w] for y in range(12)) + edges[12*w:]
            assert key not in result
            result[key] = trace(board, edges, cycle, cap=12)
        return result

    paths = collect(rows, False)
    loops = collect(restored(rows), True)
    assert paths == loops and paths
    counts = Counter(loops.values())
    assert counts[1] == expected
    print(f"{name}: {len(rows)} x {w}, covers {len(loops)}, connected {counts[1]}")


def has_cycle(rows):
    # Ordinary boards have no compiler-specific cap constraints.
    return any(trace(rows, e, True) == 1 for e in covers(rows, True))


def separate(digits, x, moves):
    rows = [[int(t) for t in row] for row in digits.split("/")]
    h, w = len(rows), len(rows[0])
    start, y, p = (0, x), 0, A
    seen = set()
    for move in moves:
        assert 0 <= y < h and 0 <= x < w and (y, x) not in seen
        assert p[0] == rows[y][x]
        seen.add((y, x))
        d = DIRECTIONS.index(move)
        p = roll(p, d)
        y, x = ((y, x+1), (y+1, x), (y, x-1), (y-1, x))[d]
    assert len(seen) == h*w and (y, x) == start and p == (1, 5, 4)
    assert not has_cycle(rows)
    print(f"{digits}: top-only yes, full pose no")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Luka Uljaj's rolling-die-np checkout")
    parser.add_argument("--prisms", action="store_true", help="also exhaust two large boards")
    args = parser.parse_args()
    # EEEESWWWWN from the top left restores the full starting pose.
    assert has_cycle([[1, 5, 6, 2, 1], [4, 5, 3, 2, 4]])
    print("15621/45324: full pose yes")
    separate("515/314", 1, "ESWWNE")
    separate("155324/346656/663333/422121", 0, "ESENEEESSSWNNWSSWNWSWNNN")
    assert roll(background(1, 0), 0) != background(1, 1)
    supplement = args.upstream.resolve() / "supplement"
    sys.path.insert(0, str(supplement))
    from board_compiler import abstract_count, board, fixed_width
    from source_to_labels import compile_board

    one = [("birth", 0), ("death", 0)]
    yes = board(*fixed_width(one))
    no = board(*fixed_width(one*2))
    compare("one loop", yes, 1)
    compare("two loops", no, 0)
    # Check the actual constant outputs, including parallel and opposite arcs.
    assert compile_board([], []) == no
    assert compile_board([], [[]]) == no
    assert compile_board([(0, 0)], [[0, 0]]) == yes
    assert compile_board([(0, 1)], [[0], [0]]) == no
    assert compile_board([(0, 1), (1, 0)], [[0, 1], [1, 0]]) == yes
    assert compile_board([(0, 1), (1, 0), (0, 1)], [[0, 1, 2], [2, 1, 0]]) == yes
    assert compile_board([(0, 0), (1, 1)], [[0, 0], [1, 1]]) == no
    assert compile_board([(0, 1), (1, 0), (2, 3), (3, 2)],
                         [[0, 1], [0, 1], [2, 3], [2, 3]]) == no
    compare("nested", board(*fixed_width([("birth", i) for i in range(4)] +
                                         [("death", 0)]*4)), 0)
    source = json.loads((supplement / "example.json").read_text())
    rows = compile_board([tuple(e) for e in source["arcs"]], source["rotations"])
    compare("three vertices", rows, 1)

    # In the shorter-cap write-up, section 4 ends each nonfinal death at
    # a-3. Test that rule and the original endpoint a-2 on the same strip.
    events = ([("birth", i) for i in range(5)] + [("switch", 5)] +
              [("death", i) for i in (1, 2, 2, 1, 0)])
    w, ops = fixed_width(events)
    compare("one switch", board(w, ops), 1)
    assert [abstract_count(events, [b]) for b in (0, 1)] == [1, 3]
    for last, expected in [(3, [5, 7]), (2, [1, 3])]:
        gates = ops[:ops.index(("switch", 5))+1]
        for a, i in zip((10, 8, 6, 4), (1, 2, 2, 1), strict=True):
            gates += [("rigid", j) for j in range(i, a-last+1)]
        gates += [("rigid", j) for j in range(1, w-2, 2)]
        assert (gates == ops) == (last == 2)
        # Independently expand each fixed-width rigid gate as a cap and
        # a cup. The initial and final pairs give the two boundary rows.
        flat = [("birth", i) for i in range(0, w, 2)]
        for kind, i in gates:
            flat += [(kind, i)] if kind == "switch" else [("death", i), ("birth", i)]
        flat += [("death", 0)] * (w//2)
        assert [abstract_count(flat, [b]) for b in (0, 1)] == expected
        short = restored(board(w, gates))[8:]
        counts = Counter(trace(short, e, True, cap=4) for e in covers(short, True))
        assert bool(counts[1]) == (last == 2)
        print(f"four-row cap through a-{last}: minimum {min(counts)} components")

    if args.prisms:
        from ribbon_sweep import runs
        for yes, grid in runs():
            compare("prism", grid, int(yes))


if __name__ == "__main__":
    main()
