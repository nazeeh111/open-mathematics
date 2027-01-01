"""Reproduce the endpoint comparisons in joins.tex. Python 3.10+, C++17.

Use --emit for the transcript. Otherwise the entire output must match
joins-counts.txt. --chart NEWFILE also exports the R16 length profiles.
--lean checks the separate Lean data and axiom report.
"""
import argparse
from collections import Counter
import difflib
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
HERE = Path(__file__).resolve().parent
R16 = (50734, 50912, 50506, 50578, 50503, 50460, 50473, 50549,
       27139, 26876, 62208, 13567, 9215, 33023, 47104, 6912)


def run(stem, graphs):
    data = "".join(" ".join(map(str, (len(g), *g)))+"\n" for g in graphs)
    fd, tmp = tempfile.mkstemp(prefix="join-"+stem+"-", dir=HERE)
    os.close(fd)
    exe = Path(tmp)
    try:
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        "-Wall", "-Wextra", stem+".cpp", "-o", exe],
                       cwd=HERE, check=True)
        result = subprocess.run([exe], input=data, cwd=HERE, text=True,
                                check=True, stdout=subprocess.PIPE)
    finally:
        exe.unlink(missing_ok=True)
    return iter(result.stdout.splitlines())


def arc(g, i, j):
    return g[i] >> j & 1


def edges(g):
    n = len(g)
    assert all(0 <= x < 1 << n and not arc(g, i, i) for i, x in enumerate(g))
    assert all(arc(g, i, j) + arc(g, j, i) == 1 for i, j in combinations(range(n), 2))
    return [(i, j) for i in range(n) for j in range(n) if arc(g, i, j)]


def old():
    """Previously certified rows and totals, whose enumeration is in loads.py."""
    lines = iter((HERE/"loads-counts.txt").read_text().splitlines())
    cases = {}
    line = next(lines, "")
    while line:
        name, n, *data = line.split()
        g = tuple(map(int, data))
        assert name not in cases and len(g) == int(n)
        label, num, *series = next(lines).split()
        assert label == "base" and int(num) == sum(map(int, series))
        assert len(series) == len(g)-2
        assert next(lines) == "tail head triangles shortcuts destroyed created total"
        d = {}
        for e in edges(g):
            x, y, b, a, lost, made, after = map(int, next(lines).split())
            assert (x, y) == e and (g[y] & ~g[x] & ~(1 << x)).bit_count() == b
            assert (g[x] & ~g[y] & ~(1 << y)).bit_count() == a
            assert b <= lost <= int(num) and a <= made and int(num)+made-lost == after
            d[e] = (lost, made)
        low = sum(i > j for i, j in d.values())
        eq = sum(i == j for i, j in d.values())
        assert next(lines) == f"decreasing {low} tied {eq} increasing {len(d)-low-eq}"
        # Ranking summaries are outside the present tests.
        line = next(lines, "")
        while line.startswith("cutoffs "):
            line = next(lines, "")
        cases[name] = (g, list(map(int, series)), d)
    assert list(cases) == ["W11", "W15", "C17", "P17", "B18", "B27", "P43+", "P43-"]
    return cases


def remaining(g, omit):
    return sorted(set(range(len(g))) - set(omit))


def modules(g, vertices):
    """Least module of an induced tournament containing each pair."""
    mask = sum(1 << v for v in vertices)
    seen = set()
    for i, j in combinations(vertices, 2):
        todo = 1 << j
        found = todo | (1 << i)
        while todo and found != mask:
            b = todo & -todo
            todo ^= b
            extra = (g[b.bit_length()-1] ^ g[i]) & mask & ~found
            found |= extra
            todo |= extra
        if found != mask:
            seen.add(found)
    return sorted(tuple(i for i in vertices if m >> i & 1) for m in seen)


def cuts(g):
    """External out-neighbors of all nonempty proper sets."""
    full = (1 << len(g))-1
    value = len(g)
    reach = [0]*(full+1)
    for m in range(1, full):
        b = m & -m
        reach[m] = reach[m ^ b] | g[b.bit_length()-1]
        if reach[m] | m != full:
            value = min(value, (reach[m] & ~m).bit_count())
    return value


def local(g, x, y, M):
    """Theorem on a specified game. M is a proposed module of the remainder."""
    R = remaining(g, (x, y))
    outside = set(R)-set(M)
    assert M and set(M) <= set(R)
    assert all(len({arc(g, v, t) for t in M}) == 1 for v in outside)
    col = {v: 2*arc(g, x, v)+arc(g, y, v) for v in R}
    p, q = [F(0)]*4, [F(0)]*4
    for i in M:
        out = sum(arc(g, i, j) for j in M)
        p[col[i]] += F(1, out+1)
        q[col[i]] += F(1, len(M)-out)
    first, last = sum(q)-q[1], sum(p)-p[1]
    test = min(first+last, first-q[3]+last+p[2], first+q[2]+last-p[0])
    ext = {col[v] for v in outside}
    ok = (test < 1 and 2 not in ext and (0 not in ext or first+q[2] <= 1)
          and (3 not in ext or last+p[2] <= 1))
    return ok, test, first+q[2], last+p[2]


def split(g, z, M):
    """The matching test on the declared one-vertex deletion."""
    assert len(M) > 1 and M in modules(g, remaining(g, (z,)))
    outside = remaining(g, (z, *M))
    assert all(len({arc(g, i, j) for j in M}) == 1 for i in outside)
    u = sum(arc(g, z, j) for j in M)
    assert 2*u >= len(M)
    P = [i for i in outside if arc(g, i, M[0])]
    Q = [i for i in outside if i not in P]
    a = P+[z]
    pairs = [(i, j) for i in Q for j in a if arc(g, i, j)]
    # Exhibit a matching reaching the smaller of the two side sizes.
    t = min(len(Q), len(a))
    assert t and any(all(pair in pairs for pair in zip(left, right))
                     for left in permutations(Q, t) for right in permutations(a, t))
    assert 2*len(M) >= 3*t+8
    return t, u, pairs


def rows16():
    g = R16
    n = len(g)
    arcs = edges(g)
    assert all(g[i] & ~(g[j] | (1 << j)) for i, j in arcs)
    # A shortcut is i -> v -> j, so verify it by a vertex loop too.
    assert all(any(arc(g, i, v) and arc(g, v, j) for v in range(n))
               for i, j in arcs)
    assert not modules(g, list(range(n))) and cuts(g) == 4
    assert local(g, 8, 9, tuple(range(8))) == (True, F(9, 10), F(9, 10), F(9, 10))
    assert not local(g, 8, 9, remaining(g, (8, 9)))[0]
    direct = run("load-direct", [g])
    dp = run("load-small", [g])
    table = {}
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            a, b, first, *rest = map(int, next(dp).split())
            assert (i, j) == (a, b) and first == arc(g, i, j)
            assert len(rest) == n-2 and min(rest) >= 0
            table[i, j] = rest
    assert next(dp, None) is None
    prof, games = [], []
    totals, results = {}, {}
    for x, y in arcs:
        i, j, *a = map(int, next(direct).split())
        loss, gain = table[y, x], table[x, y]
        assert (i, j) == (x, y) and loss == a[::2] and gain == a[1::2]
        games.append([x, y, len(prof)])
        prof.append([" ".join(map(str, v)) for v in [loss, gain]])
        totals[x, y] = sum(loss), sum(gain)
        results[x, y] = loss, gain
    assert next(direct, None) is None
    base = []
    for l in range(3, n+1):
        num, rem = divmod(sum(table[j, i][l-3] for i, j in arcs), l)
        assert rem == 0 and num > 0
        base.append(num)
    chart = dict(rows=list(map(str, g)), base=" ".join(map(str, base)),
                 games=games, profiles=prof)
    return (g, base, totals), results, chart


def blocks(g, y):
    """Joint endpoint types, deleting 0 and y in either prime example.

    For a fixed ordered subset of remaining pivots, scan the forward
    blocks. Each gap remembers whether it is empty (0), live with an
    illegal last join (1), or live with a legal last join (2).
    """
    n = len(g)
    assert n in (18, 27) and arc(g, 0, y)
    parts = [3]*5 if n == 18 else [6, 3, 3, 3, 3, 6]
    typ = [2*arc(g, 0, i)+arc(g, y, i) for i in range(n)]
    piv = [i for i in (1, 2) if i != y]
    paths = []
    off = 3
    for width in parts:
        assert all(arc(g, i, j) for i in range(3, off)
                   for j in range(off, off+width))
        local = [i for i in range(off, off+width) if i != y]
        m = Counter()
        for r in range(1, len(local)+1):
            for w in permutations(local, r):
                if all(arc(g, i, j) for i, j in zip(w, w[1:])):
                    m[sum(1 << v for v in w), w[0], w[-1]] += 1
        paths.append(m)
        off += width
    assert off == n
    counts = Counter()
    for k in range(len(piv)+1):
        for anchors in permutations(piv, k):
            # Slots before, between, and after the anchors.
            src = (None, *anchors)
            dst = (*anchors, None)
            dp = Counter({((0,)*(k+1), k, -1, -1): 1})
            for words in paths:
                @cache
                def step(flags):
                    # A new first type is reported only if the first
                    # gap was empty. A last type replaces the old one.
                    state = Counter({(0, (), -1, -1): 1})
                    for a, b, old in zip(src, dst, flags):
                        take = Counter({(0, old, -1, -1): 1})
                        for (mask, i, j), w in words.items():
                            if old or a is None or arc(g, a, i):
                                take[mask, 1+int(b is None or arc(g, j, b)),
                                     typ[i] if a is None and not old else -1,
                                     typ[j] if b is None else -1] += w
                        nxt = Counter()
                        for (used, status, first, last), w in state.items():
                            for (v, tag, f, l), mult in take.items():
                                if not v & used:
                                    nxt[used | v, status+(tag,), max(first, f),
                                        max(last, l)] += w*mult
                        state = nxt
                    out = Counter()
                    for (v, tag, f, l), w in state.items():
                        out[tag, v.bit_count(), f, l] += w
                    return out

                nxt = Counter()
                for (flags, size, first, last), w in dp.items():
                    for (tag, d, f, l), mult in step(flags).items():
                        nxt[tag, size+d, first if f < 0 else f,
                            last if l < 0 else l] += w*mult
                dp = nxt
                step.cache_clear()
            for (flags, size, first, last), w in dp.items():
                if not size or 1 in flags:
                    continue
                if not all(flags[i] or arc(g, anchors[i-1], anchors[i])
                           for i in range(1, k)):
                    continue
                if first < 0:
                    first = typ[anchors[0]]
                if last < 0:
                    last = typ[anchors[-1]]
                counts[size, first, last] += w
    return counts


def evaluate(g, counts):
    prev = []
    for t in range(1, len(g)-1):
        a = [sum(counts[t, i, j] for j in range(4)) for i in range(4)]
        b = [sum(counts[t, i, j] for i in range(4)) for j in range(4)]
        lost = sum(counts[t, i, j] for i in (1, 3) for j in (0, 1))
        made = sum(counts[t, i, j] for i in (2, 3) for j in (0, 2))
        prev.append(a+b+[lost, made])
    return prev


def bounds(a, b):
    """Three integer upper bounds on the change (counts, not fractions)."""
    assert sum(a) == sum(b)
    return (sum(a)-a[1]-b[1], a[0]+a[2]+b[2]-b[1], a[2]+b[3]+b[2]-a[1])


def collected(cases, emit):
    """Unrestricted endpoints by DP, then paired only by class marginals."""
    keys = [name for name in cases if len(cases[name][0]) <= 18]
    stream = run("joins-margins", [cases[name][0] for name in keys])
    marks = {}
    for name in keys:
        g, base, data = cases[name]
        n = len(g)
        grouped = {}
        for which in range(2):
            for e in edges(g):
                i, j, side, *nums = map(int, next(stream).split())
                assert (i, j) == e and side == which and min(nums) >= 0
                assert len(nums) == 4*(n-2)
                grouped[e, which] = [nums[t:t+4] for t in range(0, len(nums), 4)]
        totals, allcuts = [], []
        for e, (lost, made) in data.items():
            begin, end = grouped[e, 1], grouped[e, 0]
            assert begin[0] == end[0]
            tests = []
            for l in range(n-2):
                a, b = (list(map(sum, zip(*v[l:]))) for v in (begin, end))
                tests.append(min(bounds(a, b)))
            assert made-lost <= tests[0]
            if tests[0] < 0:
                totals.append(e)
            if max(tests) < 0:
                allcuts.append(e)
            if name == "R16" and e == (8, 9):
                assert tests[0] >= 0
                emit("R16 8>9 full marginal bound", tests[0])
            if name == "B18" and e in ((0, 1), (0, 3), (0, 4)):
                marks[e[1]] = [a+b for a, b in zip(begin, end)]
        emit("marginal", name, len(data), "total", len(totals), "every cutoff", len(allcuts))
    assert next(stream, None) is None
    return marks


def basins(cases, marks, emit):
    reference = iter((HERE/"basin-lengths.txt").read_text().splitlines())
    for name, targets in (("B18", (1, 3, 4)), ("B27", (1, 6, 7))):
        g, base, known = cases[name]
        n = len(g)
        rot = lambda i: i//3*3+(i+1)%3
        assert all(arc(g, rot(i), rot(j)) == arc(g, i, j)
                   for i in range(n) for j in range(n))
        assert next(reference) == f"n {n} prime yes rotation yes"
        assert next(reference).split() == ["base", "total", str(sum(base)), "lengths",
                                           "3", "through", str(n), *map(str, base)]
        assert not modules(g, list(range(n)))
        assert not any(modules(g, remaining(g, (v,))) for v in range(n))
        for y in targets:
            counts = blocks(g, y)
            record = evaluate(g, counts)
            tests = []
            if name == "B18":
                assert marks[y] == [a[:8] for a in record]
            for l in range(n-2):
                v = list(map(sum, zip(*record[l:])))
                a = bounds(v[:4], v[4:8])
                assert v[9]-v[8] <= min(a)
                tests.append(min(a))
            v = list(map(sum, zip(*record)))
            lost, made = v[-2:]
            assert known[0, y] == (lost, made)
            after = [b-a[8]+a[9] for b, a in zip(base, record)]
            assert next(reference).split() == [f"0->{y}", "total", str(sum(after)),
                                               "lengths", "3", "through", str(n),
                                               *map(str, after)]
            assert (max(tests) < 0) == (y != 1) and (made > lost) == (y == 1)
            emit(name, f"0>{y}", "starts", *v[:4], "ends", *v[4:8],
                 "lost", lost, "made", made, "bounds", *bounds(v[:4], v[4:8]),
                 "after", sum(after))
            emit("upper bounds by cutoff", *tests)
    assert next(reference, None) is None


def certificate():
    buf = []
    def emit(*args):
        buf.append(" ".join(map(str, args)))
    cases = old()
    cases["R16"], prof, chart = rows16()
    for name, (g, _, data) in cases.items():
        raw = [e for e in data if local(g, *e, remaining(g, e))[0]]
        assert all(data[e][0] > data[e][1] for e in raw)
        emit("degree on whole remainder", name, len(data), "hits", len(raw))
    for name, z, M in (("P17", 2, (0, 1, *range(3, 10))),
                       ("P43+", 2, (1, *range(24, 43))),
                       ("P43-", 3, tuple(range(24, 43)))):
        g, _, data = cases[name]
        assert not modules(g, list(range(len(g))))
        t, u, pairs = split(g, z, M)
        dec = sum(data[e][0] > data[e][1] for e in pairs)
        gain = sum(data[e][1]-data[e][0] for e in pairs)
        assert gain <= -len(pairs)
        emit("exception", name, z, "size", len(M), "wins", u, "t", t, "games",
             len(pairs), "decreasing", dec, "change sum", gain)
    marks = collected(cases, emit)
    basins(cases, marks, emit)
    g, base, data = cases["R16"]
    emit("R16", len(g), *g)
    emit("base", sum(base), *base)
    emit("prime yes connectivity 4 all shortcuts yes")
    emit("loss at 8>9", *prof[8, 9][0])
    emit("gain at 8>9", *prof[8, 9][1])
    emit("tail head lost made after")
    for (x, y), (a, b) in data.items():
        emit(x, y, a, b, sum(base)-a+b)
    lo = sum(a > b for a, b in data.values())
    eq = sum(a == b for a, b in data.values())
    emit("decreasing", lo, "tied", eq, "increasing", len(data)-lo-eq)
    loss, gain = prof[8, 9]
    assert all(sum(a) > sum(b) for a, b in
               ((loss[i:], gain[i:]) for i in range(len(loss))))
    return "\n".join(buf)+"\n", chart, [list(g), base, loss, gain]


def check(name, output):
    saved = (HERE/name).read_text()
    if output != saved:
        raise SystemExit("".join(difflib.unified_diff(saved.splitlines(True),
                         output.splitlines(True), name, "replay")))
    print("Matched", name, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    parser.add_argument("--chart")
    parser.add_argument("--lean", action="store_true")
    opt = parser.parse_args()
    text, chart, items = certificate()
    if opt.emit:
        sys.stdout.write(text)
    else:
        check("joins-counts.txt", text)
    if opt.lean:
        src = HERE/"Joins.lean"
        if not src.exists():
            src = HERE/"lean/Joins.lean"
        body = src.read_text()
        for label, row in zip(("rows", "base", "lost", "made"), items):
            data = re.findall("^def "+label+r" : List Nat := (\[[0-9,\s]+\])$",
                              body, flags=re.M)
            assert len(data) == 1 and json.loads(data[0]) == row
        report = subprocess.run([os.environ.get("LEAN", "lean"), "-j2", str(src)],
                                check=True, cwd=HERE, stdout=subprocess.PIPE, text=True)
        check("joins-axioms.txt", report.stdout)
    if opt.chart:
        with open(opt.chart, "x") as f:
            json.dump(chart, f, separators=(",", ":"))


if __name__ == "__main__":
    main()
