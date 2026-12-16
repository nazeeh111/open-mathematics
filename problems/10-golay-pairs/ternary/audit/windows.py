#!/usr/bin/env python3
"""Independent replay of the interval tiling proof.

Vertices are literal length-L histories, with no compression by equal future
occupancy. A pair of length-(L+1) windows must not double-cover at *any*
offset and must cover its central seam at L. A triple joins two such pairs.
Only the Python standard library is used.
"""
import collections
import csv
import functools
import io
import itertools
import json
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


@functools.cache
def read(name):
    return (ROOT / name).read_text()


def rows():
    return list(csv.DictReader(io.StringIO(read("ternary/pairs.tsv")), delimiter="\t"))


def orientations(a, b):
    for swap, r, s in itertools.product([0, 1], repeat=3):
        f, g = (b, a) if swap else (a, b)
        yield f"{swap}{r}{s}", f[::-1] if r else f, g[::-1] if s else g


def occupied(word):
    return {i for i, c in enumerate(word) if c != "0"}


def windows(a, b):
    # List every admissible word using *all* occupied coordinates of all
    # partial tiles. No starts further apart than L can interact.
    def mask(w):
        return sum(1 << i for i in occupied(w))
    adds = (("X", mask(a), mask(b)), ("Y", mask(b[::-1]), mask(a[::-1])))
    L = len(a) - 1
    def extend(word, h, g):
        i = len(word)
        if i > L:
            yield word, h, g
            return
        yield from extend(word + "0", h, g)
        for c, p, q in adds:
            if (p << i) & h == (q << i) & g == 0:
                yield from extend(word + c, h | (p << i), g | (q << i))
    return list(extend("", 0, 0))


def vertices(edge):
    return tuple(w[:-1] for w in edge), tuple(w[1:] for w in edge)


def cyclic(edges):
    # Iterative Kosaraju on the overlap graph of literal windows.
    adj, back = {}, {}
    arcs = []
    for edge in edges:
        u, v = vertices(edge)
        adj.setdefault(u, []).append(v)
        back.setdefault(v, []).append(u)
        arcs.append((u, v, edge))
    seen, post = set(), []
    for root in adj:
        if root in seen:
            continue
        todo = [(root, False)]
        while todo:
            u, finished = todo.pop()
            if finished:
                post.append(u)
            elif u not in seen:
                seen.add(u)
                todo.append((u, True))
                todo.extend((v, False) for v in adj.get(u, ()))
    comp = {}
    for root in reversed(post):
        if root in comp:
            continue
        comp[root] = root
        todo = [root]
        while todo:
            for u in back.get(todo.pop(), ()):
                if u not in comp:
                    todo.append(u)
                    comp[u] = root
    return [e for u, v, e in arcs if comp[u] == comp[v]]


def pair_edges(win, L):
    # Right occupancy in the channel at k and left occupancy at k+s
    # jointly cover position L, where the full history is known.
    middle = 1 << L
    return cyclic((x, y) for x, _, g in win for y, h, _ in win
                  if not g & h and (g | h) & middle)


def triple_edges(pairs):
    after = collections.defaultdict(list)
    for x, y in pairs:
        after[x].append(y)
    return cyclic((x, y, z) for x, y in pairs for z in after[y])


def fixed_point(pairs):
    # A closed orbit with an infinite chain of neighbours must occur in
    # both coordinates. Filter whole windows, stronger than filtering a
    # state obtained by merging histories with identical future effects.
    while True:
        live = {x for x, _ in pairs} & {y for _, y in pairs}
        nxt = [(x, y) for x, y in pairs if x in live and y in live]
        if len(nxt) == len(pairs):
            return pairs
        pairs = cyclic(nxt)


def cycles(triples):
    # Test uniqueness of the two neighbours of each nonisolated vertex.
    nxt = {}
    for edge in triples:
        u, v = vertices(edge)
        assert u not in nxt
        nxt[u] = v
    assert set(nxt.values()) == set(nxt)
    while nxt:
        u = root = next(iter(nxt))
        cycle = []
        while True:
            cycle.append(u)
            u = nxt.pop(u)
            if u == root:
                break
        yield tuple("".join(row[-1] for row in chan) for chan in zip(*cycle))


def analyze(loops, w, L):
    keep, moves = 0, {}
    for loop in loops:
        P = len(loop[0])
        if any("0" * L not in word * (L // P + 2) for word in loop):
            continue
        keep += 1
        types, phases = [], []
        for word in loop:
            assert all(word[r:] + word[:r] != word for r in range(1, P))
            positions = [i for i, c in enumerate(word) if c != "0"]
            if P == w:
                assert len(positions) == 1
                phases.append(positions[0])
                types.append(word[positions[0]])
            else:
                assert P == 2*w and len(positions) == 2 and "X" in word and "Y" in word
                x, y = word.index("X"), word.index("Y")
                phases.append(x)
                types.append(str((y-x) % P))
        for i in (0, 1):
            a, b = types[i:i+2]
            assert (a == b) == (P == 2*w)
            step = b, (phases[i+1]-phases[i]) % P
            assert moves.setdefault(a, step) == step
    return dict(periods=sorted(len(c[0]) for c in loops), kept=keep,
                moves=sorted([a, b, delta] for a, (b, delta) in moves.items()))


def blocks(a, b):
    # All positive reduced spacings permitted in one block. Try either
    # orientation at zero, then place the other at the first uncovered site.
    A, B = occupied(a), occupied(b)
    w, L = len(A)+len(B), len(a)-1
    full = set(range(2*w))
    for g in range(1, 2*w):
        for s in range(1, 2*w-L*g):
            if math.gcd(g, s) != 1:
                continue
            t = {g*i for i in A} | {s+g*i for i in B}
            if len(t) < w:
                continue
            reverse = {max(t)-x for x in t}
            for swap, (first, second) in enumerate([(t, reverse), (reverse, t)]):
                holes = full - first
                shift = min(holes)
                if {shift+i for i in second} == holes:
                    yield [g, s, shift if swap else 0, 0 if swap else shift]


def raw_occupancy_edges(win, L):
    # Count distinct compressed transitions only as an ancillary check.
    # Remove all contributions of the last letter by restricting to
    # zero-ending windows to determine possible predecessor states.
    states = {(h >> L, g >> L) for word, h, g in win if word[-1] == "0"}
    return len(states) + sum(
        len({(h >> L, g >> L) for word, h, g in win if word[-1] == c})
        for c in ("X", "Y"))



def projected_check(win, pairs, L, expected_triples):
    # Recover the paper's compressed edge identities *after* the literal
    # window computation. Every closed walk in the compressed graph lifts
    # to an actual window walk, by reading its preceding L letters.
    label = {w: (w[-1], h >> L, g >> L) for w, h, g in win}
    active = set(label.values())
    sizes = []
    while active:
        arcs = {(label[a], label[b]) for a, b in pairs}
        sizes.append([len(active), len(arcs)])
        both = {x for x, _ in arcs} & {y for _, y in arcs}
        if both == active:
            break
        active = both
        pairs = cyclic((x, y) for x, y in pairs if label[x] in active and label[y] in active)
    triples = triple_edges(pairs)
    assert set(triples) == set(expected_triples)
    # Verify the simple-cycle condition also after collapsing histories.
    start, end = set(), set()
    for triple in triples:
        src, dst = [], []
        for word in triple:
            c, h, g = label[word]
            _, a, b = label["0"*L + c]
            assert a & h == a and b & g == b
            src.append((h ^ a, g ^ b))
            dst.append((h >> 1, g >> 1))
        start.add(tuple(src))
        end.add(tuple(dst))
    assert start == end and len(start) == len(triples)
    return sizes


def run():
    expected_rows = [json.loads(line) for line in read("ternary/records/channels.jsonl").splitlines()]
    expected = {(row["number"], row["order"]): row for row in expected_rows}
    totals = collections.defaultdict(lambda: [0, 0, 0, 0])
    results, diffs, first_only, wins = [], [], [], []
    for i, data in enumerate(rows(), 1):
        w = int(data["weight"])
        if w == 5:
            continue
        for order, a, b in orientations(data["row1"], data["row2"]):
            L = len(a)-1
            assert a[0] != "0" and b[0] != "0" and a[-1] != "0" and b[-1] != "0"
            assert len(a) == len(b) and math.gcd(*occupied(a), *occupied(b)) == 1
            key = (i, order)
            win = windows(a, b)
            both = pair_edges(win, L)
            fixed = fixed_point(both)
            surviving = triple_edges(fixed)
            unrestricted = triple_edges(both)
            if set(unrestricted) != set(surviving):
                first_only.append(key)
            info = analyze(list(cycles(surviving)), w, L)
            info["blocks"] = list(blocks(a, b))
            info["sizes"] = projected_check(win, both, L, surviving)
            info.update(number=i, weight=w, order=order)
            match = expected[key]
            for k in info:
                if info[k] != match[k]:
                    diffs.append((key, k, info[k], match[k]))
            if raw_occupancy_edges(win, L) != match["sizes"][0][0]:
                diffs.append((key, "initial occupancy edge count"))
            info.update(windows=len(win), paired=len(both), fixed=len(fixed),
                        triple_edges=len(surviving), before_projection=len(unrestricted))
            results.append(info)
            count = totals[w]
            count[0] += 1
            count[1] += bool(info["periods"])
            count[2] += bool(info["kept"])
            count[3] += bool(info["blocks"])
            if info["blocks"]:
                wins.append((key, info["blocks"]))
    assert len(results) == len(expected_rows) == len(expected) == 344
    print("Orientations, triple cycles present, retained, blocks", dict(totals))
    print("All successful blocks", wins)
    print("Where triple edges would differ without projection", first_only)
    print("Differences from records", len(diffs), diffs[:20])
    squares = re.findall(r"\\texttt\{([+0-]{27})\}", read("ternary/ternary.tex"))
    assert len(squares) == 4
    for a, b in (squares[:2], squares[2:]):
        for _, f, g in orientations(a, b):
            win = windows(f, g)
            assert raw_occupancy_edges(win, 26) == 54
            assert not pair_edges(win, 26)
    print("Weight 25, all 16 orientations have 54 occupancy edges and no periodic pair.")
    assert not diffs


if __name__ == "__main__":
    run()
