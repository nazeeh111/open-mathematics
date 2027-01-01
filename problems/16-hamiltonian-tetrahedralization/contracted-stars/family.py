"""The two triangulated strips, the surrounding disk and their short cycles."""

from collections import defaultdict
from itertools import pairwise

STEPS = ((1, 2), (2, 1), (2, 2), (1, 2), (2, 2), (2, 1), (1, 2), (2, 2))


def cyclic(row):
    return zip(row, row[1:] + row[:1])


def edge(a, b):
    assert a != b
    return (a, b) if a < b else (b, a)


def sides(t):
    return tuple(edge(a, b) for a, b in cyclic(t))


def neighbors(faces):
    near = defaultdict(set)
    for t in faces:
        for a, b in sides(t):
            near[a].add(b)
            near[b].add(a)
    return near


def edges(faces):
    incidence = defaultdict(list)
    for i, t in enumerate(faces):
        for a, b in sides(t):
            incidence[a, b].append(i)
    return incidence


class Family:
    """The site numbers follow the construction order, starting at 0,1,2."""

    def __init__(self, k):
        assert k >= 1
        self.n = 0
        self.faces = []
        self.front = []
        self.branch = []
        self.seams = []
        self.pieces = []
        self.stages = []
        self.left()
        for _ in range(k):
            self.band()
        self.right()
        assert (self.n, len(self.faces)) == (32 + 147 * k, 60 + 294 * k)

    def sites(self, n):
        self.n += n
        return list(range(self.n - n, self.n))

    def triangle(self, a, b, c):
        self.faces.append((a, b, c))

    def cap(self, rim):
        (z,) = self.sites(1)
        for a, b in cyclic(rim):
            self.triangle(a, b, z)
        return z

    def grow(self, side, choice):
        a, b = self.front[side]
        (c,) = self.sites(1)
        self.branch.append(len(self.faces))
        self.triangle(a, b, c)
        if choice == "R":
            self.front[side] = a, c
        else:
            assert choice == "L"
            self.front[side] = c, b
        return c

    def ladder(self, upper, lower):
        """The lower site i sees upper i and i+1, when present."""
        assert abs(len(upper) - len(lower)) <= 1
        for i, (a, b) in enumerate(pairwise(upper)):
            self.triangle(a, b, lower[i])
        for i, (a, b) in enumerate(pairwise(lower)):
            self.triangle(a, b, upper[i + 1])

    def end_piece(self, count):
        begin = sum(map(len, self.pieces))
        assert len(self.faces) - begin == count
        self.pieces.append(self.faces[begin:])
        if count != 19:
            (a, b), (c, d) = self.front
            l, r = self.low
            self.seams.append([a, b, d, c, *r, self.pole, *reversed(l)])

    def left(self):
        a, b, c = self.sites(3)
        self.triangle(a, b, c)
        self.front = [(a, b), (c, b)]
        top, back = [], []
        for side in (0, 1):
            u, v, w, x, y = (self.grow(side, j) for j in "RLRLR")
            top.append([u, w, y])
            back.append([v, x])
        self.cap([b, *top[0], *reversed(top[1])])
        outer = [*reversed(back[0]), a, c, *back[1]]
        g, h = self.sites(6), self.sites(5)
        self.ladder(outer, g)
        self.ladder(g, h)
        (self.pole,) = self.sites(1)
        for i, j in pairwise(h):
            self.triangle(i, j, self.pole)
        self.low = [(g[0], h[0]), (g[-1], h[-1])]
        self.end_piece(41)

    def lower_strip(self, rails):
        old = self.pole
        for j in range(11):
            (p,) = self.sites(1)
            for side in (0, 1):
                a, b = rails[side][j : j + 2]
                g, h = self.low[side]
                u, v = self.sites(2)
                # X points backwards along the outer rail, Y forwards.
                if side == 0:
                    self.ladder([b, a], [u, g])
                else:
                    self.ladder([a, b], [g, u])
                self.ladder([u, g], [v, h])
                self.ladder([v, h], [p, old])
                self.low[side] = u, v
            old = p
        self.pole = old

    def band(self):
        start = self.n
        rails = [[a] for a, b in self.front]
        for rules in (STEPS, [(y, x) for x, y in STEPS]):
            rungs = [tuple(b for a, b in self.front)]
            begin = len(self.branch)
            for pair in rules:
                rows = []
                for side, m in enumerate(pair):
                    row = [self.front[side][1], self.grow(side, "R")]
                    if m == 2:
                        rails[side].append(self.grow(side, "L"))
                        row.append(self.grow(side, "R"))
                    rows.append(row)
                self.cap([*rows[0], *reversed(rows[1])])
                rungs.append(tuple(b for a, b in self.front))
            group = self.branch[begin:]
            assert len(group) == 38
            self.stages.append((group, rungs))
        assert list(map(len, rails)) == [12, 12]
        self.lower_strip(rails)
        assert self.n - start == 147
        self.end_piece(294)

    def right(self):
        (a, b), (c, d) = self.front
        (g, h), (u, v) = self.low
        inner = [u, *self.sites(2), g]
        self.ladder([c, d, b, a], inner)
        chain = [v, *self.sites(3), h]
        self.ladder(chain, inner)
        (z,) = self.sites(1)
        self.triangle(self.pole, v, z)
        self.triangle(self.pole, h, z)
        for x, y in pairwise(chain):
            self.triangle(x, y, z)
        self.end_piece(19)
