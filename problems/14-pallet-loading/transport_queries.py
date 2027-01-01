"""Path words for a rectangle tiling with unit vacancies.

Use Transport.encode(W,H,a,b,tiles) to get (holes, data), then construct
Transport(W,H,a,b,holes,data). Tiles are (x,y,width,height). Call query on
a list of integer grid points joined by board-parallel segments. The first
and last must lie on a wall or on the perimeter of a vacancy.

A word is a tuple of nonzero (axis, power) syllables, axis 0 horizontal
and axis 1 vertical. Reading a submitted description gives its claimed
values. It does not decide whether an underlying tiling exists.
"""

from itertools import pairwise, product

from transport_codec import dumps, loads, need, ordinary, setup
from transport_graph import instance
from transport_normal import encode as encode_arcs
from transport_normal import search, word


def inverse(sequence):
    return tuple((k, -v) for k, v in reversed(sequence))


def reduce_word(d, *parts):
    answer = []
    for part in parts:
        for axis, e in part:
            if answer and answer[-1][0] == axis:
                e += answer.pop()[1]
            if e % d:
                answer.append((axis, e % d))
    return tuple(answer)


class Transport:
    @staticmethod
    def encode(W, H, a, b, tiles):
        """Read an explicit physical tiling. Return the common vacancy list
        and the two binary records keyed by their moduli."""
        setup(W, H, a, b, a, ())
        T = list(tiles)
        occupied = set()
        for x, y, w, h in T:
            need(all(type(v) is int for v in (x, y, w, h)))
            need(
                (w, h) in ((a, b), (b, a))
                and 0 <= x < x + w <= W
                and 0 <= y < y + h <= H
            )
            for v in product(range(x, x + w), range(y, y + h)):
                need(v not in occupied, "overlapping tiles")
                occupied.add(v)
        data = {}
        for d in (a, b):
            _, _, arcs, holes, _, N, eps = instance(W, H, a, b, T, d)
            code, _ = encode_arcs(W, H, d, N, eps, arcs)
            data[d] = dumps(W, H, a, b, d, holes, code)
        return sorted(holes), data

    def __init__(self, W, H, a, b, holes, data):
        setup(W, H, a, b, a, holes)
        need(isinstance(data, dict) and set(data) == {a, b}, "missing or extra modulus")
        self.W, self.H = W, H
        self.holes = set(holes)
        self.values = {}
        self.meridians = {}
        for d, h in ((a, b), (b, a)):
            N, _, _, eps = setup(W, H, a, b, d, holes)
            net = loads(W, H, a, b, d, holes, data[d])
            db = search(net)
            cache = {}
            curves = []
            for i, j in sorted(self.holes, key=lambda p: (p[0], -p[1])):
                path = [
                    (0, 0),
                    (4 * i, 0),
                    (4 * i, 4 * j),
                    (4 * i + 2, 4 * j + 2 - eps),
                ]
                access = ordinary(word(path, db, net, d, N), d, h, 0, i)
                cache[i, j] = access
                clockwise = ((1, 1), (0, 1), (1, -1), (0, -1))
                curves.append(
                    (i, j, reduce_word(d, access, clockwise, inverse(access)))
                )
            self.values[d] = cache
            self.meridians[d] = curves

    def _reference(self, p, d):
        x, y = p
        if y == 0 or x in (0, self.W):
            return [(0, 0), (x, 0), p], reduce_word(d, ((0, x), (1, y)))
        if y == self.H:
            return [(0, 0), (0, y), p], reduce_word(d, ((1, y), (0, x)))
        for u, v in product((x - 1, x), (y - 1, y)):
            if (u, v) in self.holes:
                prefix = self.values[d][u, v]
                return [(0, 0), (u, 0), (u, v), (x, v), p], reduce_word(
                    d, prefix, ((0, x - u), (1, y - v))
                )
        raise ValueError("endpoint requires a boundary or vacancy corner")

    def _horizontal_loops(self, path, d):
        # The canonical paths to neighboring vertices cancel vertically.
        # Eastward they leave the clockwise loops of the vacancies below
        # the segment. Read columns from left to right and each from above.
        curves = self.meridians[d]
        for (x, y), (r, s) in pairwise(path):
            if x == r:
                continue
            need(s == y, "diagonal query step")
            for i, j, M in curves if x < r else reversed(curves):
                if min(x, r) <= i < max(x, r) and j < y:
                    yield from M if x < r else inverse(M)

    def query(self, points):
        """Return both path words as a dictionary indexed by d."""
        path = list(points)
        need(
            path
            and all(
                type(x) is int
                and type(y) is int
                and 0 <= x <= self.W
                and 0 <= y <= self.H
                for x, y in path
            ),
            "outside the board",
        )
        ans = {}
        for d in self.values:
            pre, g = self._reference(path[0], d)
            post, f = self._reference(path[-1], d)
            loop = pre + path + post[::-1]
            ans[d] = reduce_word(d, inverse(g), self._horizontal_loops(loop, d), f)
        return ans
