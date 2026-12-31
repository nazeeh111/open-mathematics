"""Exact work at minimum parallel depth for powers of two (Theorem 8.1)."""
from itertools import combinations
from depth import A, B, Schedule, cell, spatial, validate


def has_cycle(mesh):
    """Open the sixth mark at 05 and test the other five as extra vertices.

    The five virtual vertices have only their prescribed two link ends.
    All ordinary graph edges are determined by three common labels.
    """
    cells = sorted(mesh)
    labels = [set(t) for t in cells]
    links = [{j for j, y in enumerate(labels) if len(x & y) == 3} for x in labels]

    def owners(i, k):
        out = []
        for p in ("A", "B"):
            x, = [j for j, t in enumerate(labels) if {p, str(i), str(k)} <= t]
            out.append(x)
        return out

    for i in range(5):
        u, v = owners(i, i+1)
        mark = len(links)
        links.append({u, v})
        links[u].add(mark)
        links[v].add(mark)
    start, end = owners(0, 5)

    def path(v, remaining):
        if v == end:
            return not remaining
        return any(path(w, remaining-{w}) for w in links[v] & remaining)

    return path(start, set(range(len(links)))-{start})


def six():
    """For each forced shape enumerate all strict nonaxial moves to depth 3."""
    moves = []
    for five in combinations("A012345B", 5):
        if "A" in five and "B" in five:
            continue
        c = ["".join(five[:i]+five[i+1:]) for i in range(5)]
        old, new = {c[1], c[3]}, {c[0], c[2], c[4]}
        moves.extend([(old, new), (new, old)])
    for initial in ("012 024 234 045", "015 135 123 345"):
        cells = frozenset(t for tri in initial.split() for t in ("A"+tri, tri+"B"))
        states = {cells}
        sizes = []
        for depth in range(4):
            sizes.append(len(states))
            assert not any(has_cycle(m) for m in states)
            if depth < 3:
                states = {(m-old) | new for m in states for old, new in moves
                          if old <= m and new.isdisjoint(m)}
        assert sizes == [1, 3, 9, 15]
        print(initial, ":", sizes, "no full marked cycle")


class Power(Schedule):
    """Schedule on the integer moment curve, with both pole choices available."""

    def left_flip(self, i, b, c, d, rnd):
        """In the oriented four-set i,b,c,d change bd to ic in layer A."""
        self.plan[rnd].append((
            {cell(A, i, b, d), cell(A, b, c, d)},
            {cell(A, i, b, c), cell(A, i, c, d), cell(i, b, c, d)}))

    def top(self, i, k, j):
        """Closing side of a block at even height, without using its parent."""
        assert i+2**j == k and j >= 2 and j % 2 == 0
        if j == 2:
            return self.perfect(i, k)[0]
        b = i+2**(j-2)
        c = b+2**(j-3)
        d = c+2**(j-3)
        p01 = self.top(i, b, j-2)
        p12 = self.perfect(b, c)[0]
        p23 = self.perfect(c, d)[0]
        p34 = self.perfect(d, k)[0]
        self.merge(b, c, d, j-2)
        self.merge(i, b, d, j-1)
        self.merge(i, d, k, j)
        self.left_flip(i, b, c, d, j+1)
        self.plan[j+1].append((
            {cell(B, i, b, d), cell(B, i, d, k)},
            {cell(B, i, b, k), cell(B, b, d, k), cell(i, b, d, k)}))
        return [cell(A, i, d, k), *p34, cell(B, b, d, k), cell(i, b, d, k),
                cell(i, b, c, d), cell(A, i, c, d), *p23, cell(B, b, c, d),
                *reversed(p12), cell(A, i, b, c), *p01, cell(B, i, b, k)]

    def via_parent(self, i, k, j, pole):
        b = (i+k)//2
        p12 = self.perfect(i, b)[0]
        p23 = self.perfect(b, k)[0]
        self.merge(i, b, k, j)
        self.left_flip(0, i, b, k, j+2)
        mid = [cell(A, 0, b, k), *p23, cell(B, i, b, k),
               *reversed(p12), cell(A, 0, i, b)]
        head = [cell(B, 0, i, k), cell(0, i, b, k)]
        return head+mid if pole == B else mid+head[::-1]

    def optimum(self, h):
        assert self.m == 2**h
        path = [cell(A, B, 0, self.m)]
        pole = A if h % 2 == 0 else B
        for j in reversed(range(h)):
            i, k = 2**j, 2**(j+1)
            self.merge(0, i, k, j+1)
            other = B if pole == A else A
            if j > 0 and j % 2 == 0 and j < h-1:
                path.extend(self.via_parent(i, k, j, pole))
            else:
                sub = self.top(i, k, j) if j and j % 2 == 0 else self.perfect(i, k)[0]
                path.append(cell(pole, 0, i, k))
                path.extend(sub if pole == A else reversed(sub))
                path.append(cell(other, 0, i, k))
            pole = other
        return validate(self.pts, self.m, self.plan, path)


def main():
    assert __debug__, "Run without -O"
    six()
    print("height sectors flips")
    for h in range(1, 11):
        m = 2**h
        got = Power(spatial(m, "moment"), m).optimum(h)
        bound = m-1+sum((1 << j)//3 for j in range(1, h))
        assert got == (h, bound+(h >= 3 and h % 2 == 1))
        print(h, m, got[1])


if __name__ == "__main__":
    main()
