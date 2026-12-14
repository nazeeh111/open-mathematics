"""Classify interval tilings from primitive supports without a span cutoff.

The inputs in pairs.tsv are independently checked by catalog.py. The present
calculation checks every orientation and all positive dilation/offset ratios.
"""
import csv
import json
from collections import Counter, defaultdict
from itertools import product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def edges(a, b):
    """Store the already occupied future sites for the two covering sums."""
    reverse = lambda s: sum(1 << (max(s)-i) for i in s)
    bits = lambda s: sum(1 << i for i in s)
    letters = [(0, 0), (bits(a), bits(b)), (reverse(b), reverse(a))]
    states = [(0, 0)]
    index = {states[0]: 0}
    graph = []
    for src, (x, y) in enumerate(states):
        for kind, (u, v) in enumerate(letters):
            if (x & u) or (y & v):
                continue
            dest = ((x | u) >> 1, (y | v) >> 1)
            if dest not in index:
                index[dest] = len(states)
                states.append(dest)
            graph.append((src, index[dest], (x | u) & 1, 1-((y | v) & 1), (kind,)))
    return graph


def cyclic(graph):
    """Kosaraju's algorithm, retaining the edges on directed cycles."""
    out = defaultdict(list)
    back = defaultdict(list)
    for u, v, *_ in graph:
        out[u].append(v)
        back[v].append(u)
    order = []
    seen = set()
    for start in list(out):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(out[start]))]
        while stack:
            node, neighbors = stack[-1]
            nxt = next(neighbors, None)
            if nxt is None:
                order.append(node)
                stack.pop()
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, iter(out[nxt])))
    component = {}
    for start in reversed(order):
        if start in component:
            continue
        component[start] = start
        todo = [start]
        for node in todo:
            for old in back[node]:
                if old not in component:
                    component[old] = start
                    todo.append(old)
    return [e for e in graph if component[e[0]] == component[e[1]]]


def join(left, right):
    return [((u, x), (v, y), h, f, word+more, i, j)
            for i, (u, v, h, match, word) in enumerate(left)
            for j, (x, y, want, f, more) in enumerate(right) if match == want]


def triples(a, b):
    base = edges(a, b)
    sizes = []
    while base:
        pairs = cyclic(join(base, base))
        sizes.append([len(base), len(pairs)])
        kept = {e[5] for e in pairs} & {e[6] for e in pairs}
        if len(kept) == len(base):
            break
        base = [edge for i, edge in enumerate(base) if i in kept]
    if not base:
        return sizes, []
    graph = cyclic(join([e[:5] for e in pairs], base))
    # Every retained triple component must be a single simple cycle.
    succ = {u: (v, word) for u, v, _, _, word, _, _ in graph}
    assert len(succ) == len(graph) and set(succ) == {e[1] for e in graph}
    cycles = []
    while succ:
        v = start = next(iter(succ))
        letters = []
        while v in succ:
            v, word = succ.pop(v)
            letters.append(word)
        assert v == start
        cycles.append(list(zip(*letters)))
    return sizes, cycles


def spaced(word, span):
    # Every channel must see at least span consecutive empty positions.
    if not any(word):
        return True
    return any(all(word[(i+j) % len(word)] == 0 for j in range(span))
               for i in range(len(word)))


def phase(word, weight):
    m = len(word)
    assert any(word)
    if m == weight:
        assert word.count(0) == weight-1
        if 1 in word:
            return "X", word.index(1)
        return "Y", word.index(2)
    assert m == 2*weight and word.count(1) == word.count(2) == 1
    i = word.index(1)
    return str((word.index(2)-i) % m), i


def transitions(cycles, weight, span):
    rule = {}
    good = 0
    for words in cycles:
        if not all(spaced(word, span) for word in words):
            continue
        good += 1
        for a, b in zip(words, words[1:]):
            t, u = phase(a, weight)
            s, v = phase(b, weight)
            if t in ("X", "Y"):
                assert {s, t} == {"X", "Y"}
            else:
                assert s == t
            move = (s, (v-u) % len(a))
            assert rule.setdefault(t, move) == move
    assert set(rule) == {s for s, _ in rule.values()}
    return good, sorted((t, s, shift) for t, (s, shift) in rule.items())


def one_block(a, b):
    """Both orientations must appear once, at the two extreme starts."""
    length = 2*(len(a)+len(b))
    span = max(a)
    assert span == max(b)
    result = []
    for g in range(1, length//span+1):
        for s in range(1, length-g*span):
            if gcd(g, s) != 1:
                continue
            t = {g*i for i in a} | {s+g*i for i in b}
            if len(t) != length//2:
                continue
            end = length-1-max(t)
            for x, y in ((0, end), (end, 0)):
                sites = {x+i for i in t} | {y+max(t)-i for i in t}
                if sites == set(range(length)):
                    result.append([g, s, x, y])
    return result


def orientations(first, second):
    rows = first, second
    for swap, left, right in product(range(2), repeat=3):
        x = rows[swap][::1-2*left]
        y = rows[1-swap][::1-2*right]
        a, b = (tuple(i for i, c in enumerate(r) if c != "0") for r in (x, y))
        yield f"{swap}{left}{right}", a, b


def results():
    with (ROOT / "pairs.tsv").open() as f:
        records = list(csv.DictReader(f, delimiter="\t"))
    for i, row in enumerate(records, start=1):
        w = int(row["weight"])
        if w == 5:       # treated analytically in the earlier paper
            continue
        assert w in (8, 10, 13, 16, 17)
        for order, a, b in orientations(row["row1"], row["row2"]):
            assert a[0] == b[0] == 0 and len(a)+len(b) == w
            sizes, cycles = triples(a, b)
            good, moves = transitions(cycles, w, max(a))
            blocks = one_block(a, b)
            assert not blocks or good
            assert len(blocks) <= 1 and (not blocks or blocks[0][0] == 1)
            yield dict(number=i, weight=w, order=order, sizes=sizes,
                       periods=sorted(map(lambda v: len(v[0]), cycles)),
                       kept=good, moves=moves, blocks=blocks)


def encode(data):
    return "".join(json.dumps(record, separators=(",", ":"))+"\n" for record in data)


def report(data):
    for w in (8, 10, 13, 16, 17):
        rows = [r for r in data if r["weight"] == w]
        print(w, len(rows), sum(bool(r["periods"]) for r in rows),
              sum(bool(r["kept"]) for r in rows), sum(bool(r["blocks"]) for r in rows),
              max(r["sizes"][0][0] for r in rows),
              sorted({r["number"] for r in rows if r["blocks"]}))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("rerun without -O")
    data = list(results())
    assert encode(data) == (ROOT / "records" / "channels.jsonl").read_text()
    print("weight orientations on_cycles after_tail one_block max_edges classes")
    report(data)
