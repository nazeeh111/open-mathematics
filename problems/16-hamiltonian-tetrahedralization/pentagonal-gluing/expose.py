"""Complete the pentagonal disk around a deleted blue vertex, in cyclic order."""

from collections import defaultdict
from functools import cache
from itertools import product

from check import expand
from cycles import first, second, partners, tail1, tail2, zero
from disks import Patch
from tracks import COLUMN, CUT, GAP, L, TRI, WIRE, X, glue, multiply, pack


XL = glue("ABCD", ("ABu", GAP), ("CDu", TRI))
XR = glue("ABCD", ("ABu", TRI), ("CDu", GAP))
VACANT = glue("ABCDE", ("AB", WIRE), ("CDE", GAP))


class Ring(Patch):
    """Place strips and exposed leaves between successive columns."""

    def __init__(self, flags, row):
        self.protected = set()
        self.faces = []
        self.rim = set()
        self.incomplete = set()
        self.leaves = []
        self.columns = []
        self.strips = []
        self.g = self.r = 0
        for i, flag in enumerate(flags):
            self.rim.add(self.red())
            if i < len(row):
                chain, m = row[i]
                patch = Patch(chain, "strip", m)
                self.strips.append((len(self.faces), patch))
                self.rim.add(f"s{i}x0")

                def local(v):
                    if v == "p":
                        return v
                    if v.startswith("g"):
                        return "g" + str(self.g + int(v[1:]))
                    if v.startswith("r"):
                        return "r" + str(self.r + int(v[1:]))
                    assert v.startswith("x")
                    return f"s{i}" + v

                self.incomplete.update(map(local, patch.incomplete))
                self.protected.update(len(self.faces) + u for u in patch.protected)
                for t in patch.faces:
                    self.triangle(*map(local, t))
                self.r += patch.r
                self.g += patch.g
            else:
                self.leaves.append(len(self.faces))
                before = self.red()
                self.r += 1
                self.triangle(self.green(), before, self.red())
            self.columns.append(len(self.faces) if flag else None)
            if flag:
                left = self.green()
                self.g += 1
                self.triangle("p", left, self.green())
                self.triangle(self.red(), left, self.green())

        assert len(self.rim) == 5
        self.narrow = not self.protected and not self.incomplete and self.g < 5
        if not self.narrow:
            def close(v):
                if v == self.green():
                    return "g0"
                if v == self.red():
                    return "r0"
                return v
            self.faces = [tuple(map(close, f)) for f in self.faces]
            self.incomplete = set(map(close, self.incomplete))
            assert all(len(set(t)) == 3 for t in self.faces)
            self.prepare()

    def table(self, omitted=()):
        leaves = tuple(VACANT if i in omitted else L for i in self.leaves)
        cols = tuple(X[0] if i is None else XL if i in omitted else
                     XR if i+1 in omitted else X[1] for i in self.columns)
        if not self.strips:
            return zero(leaves, cols)
        arms = [pack(z.table({u - start for u in omitted}))
                for start, z in self.strips]
        if len(arms) == 1:
            return {w for w, mask in first(tail1(leaves, cols)).items() if arms[0] & mask}
        col = {X[0]: COLUMN[0], X[1]: COLUMN[1], XL: CUT["T"], XR: CUT["S"]}[cols[0]]
        a = multiply(arms[0], col)
        return {w for w, row in second(tail2(leaves[0], *cols[1:])).items()
                if arms[1] & partners(a, row)}


def exposures(bad, seed, back):
    """Merge repeated visits to the same shape and hidden tables at each depth."""
    def initial(chain, m):
        if m is None:
            yield chain, m
        else:
            a, = chain
            for c in expand(a):
                yield (c,), m

    @cache
    def previous(m):
        steps = []
        if m in seed:
            steps.append((seed[m], None))
        for context, prev in back.get(m, ()):
            steps.extend((actual, prev) for actual in expand(context))
        assert steps
        return steps

    active = set()
    for b in range(3):
        counts = []
        current = defaultdict(set)
        for (flags, row), targets in bad.items():
            if len(row) != b:
                continue
            for arms in product(*(initial(*t) for t in row)):
                current[flags, arms].update(targets)
        for level in range(1, 4):
            onward = defaultdict(set)
            requests = narrow = pairs = more = 0
            for (flags, row), need in current.items():
                requests += len(need)
                disk = Ring(flags, row)
                if disk.narrow:
                    narrow += 1
                    continue
                for k in (1, 2):
                    opts = disk.alternatives(k, need)
                    need = {w for w in need if disk.hits(opts[w])}
                    if not need:
                        break
                    if k == 1:
                        pairs += len(need)
                if need:
                    more += 1
                    hidden = [(len(previous(m)), i) for i, (_, m) in enumerate(row)
                              if m is not None]
                    assert hidden and level < 3, (flags, row, need)
                    _, i = min(hidden)
                    chain, m = row[i]
                    active.add(m)
                    for new, v in previous(m):
                        update = row[:i] + ((chain + (new,), v),) + row[i+1:]
                        onward[flags, update].update(need)
            counts.append((len(current), requests, narrow, pairs, more))
            current = onward
            if not current:
                break
        assert not current
        print("Blue neighbors", b, "exposures", counts, flush=True)
    print("Exposed child labels", len(active), flush=True)
    assert len(active) == 29
    return active
