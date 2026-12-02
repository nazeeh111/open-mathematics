#!/usr/bin/env python3
"""Exact realizations of prescribed-direction transfer rings."""
from fractions import Fraction


class RingField:
    """Q[t] with t^(2m)=t^m+1, ordered at its positive real root t>1."""

    def __init__(self, modules):
        if modules not in (1, 2, 4):
            raise ValueError("This verifier supports 1, 2 or 4 variable modules")
        self.m = modules
        self.degree = 2 * modules
        self.zero = self.constant(0)
        self.one = self.constant(1)
        self.t = (0, 1) + (0,) * (self.degree - 2)
        self.lower, self.upper = Fraction(1), Fraction(2)

    def constant(self, value):
        return (value,) + (0,) * (self.degree - 1)

    @staticmethod
    def add(a, b):
        return tuple(x + y for x, y in zip(a, b))

    @staticmethod
    def sub(a, b):
        return tuple(x - y for x, y in zip(a, b))

    def mul(self, a, b):
        coefficients = [0] * (2 * self.degree - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        coefficients[i + j] += x * y
        for i in range(len(coefficients) - 1, self.degree - 1, -1):
            coefficients[i - self.m] += coefficients[i]
            coefficients[i - self.degree] += coefficients[i]
        return tuple(coefficients[:self.degree])

    def inverse(self, value):
        columns = []
        power = self.one
        for _ in range(self.degree):
            columns.append(self.mul(power, value))
            power = self.mul(power, self.t)
        rows = [[Fraction(c) for c in row] + [Fraction(i == 0)]
                for i, row in enumerate(zip(*columns))]
        for i in range(self.degree):
            pivot = next(j for j in range(i, self.degree) if rows[j][i])
            rows[i], rows[pivot] = rows[pivot], rows[i]
            rows[i] = [c / rows[i][i] for c in rows[i]]
            for j, row in enumerate(rows):
                if j != i and row[i]:
                    rows[j] = [a - row[i] * b for a, b in zip(row, rows[i])]
        result = tuple(row[-1] for row in rows)
        assert self.mul(value, result) == self.one
        return result

    def sign(self, value):
        if value == self.zero:
            return 0
        # t has degree 2m. Initially phi has norm -1, so is not a square.
        # Each subsequent square root has negative relative norm and again
        # cannot be a square at the positive real embedding.
        while True:
            low = high = Fraction(0)
            for exponent, coefficient in enumerate(value):
                if coefficient:
                    ends = (coefficient * self.lower**exponent, coefficient * self.upper**exponent)
                    low += min(ends)
                    high += max(ends)
            if low > 0 or high < 0:
                return 1 if low > 0 else -1
            mid = (self.lower + self.upper) / 2
            power = mid**self.m
            if power * power - power - 1 < 0:
                self.lower = mid
            else:
                self.upper = mid


def construct(field, offsets):
    m, t = field.m, field.t
    z, one = field.zero, field.one
    add, sub, mul = field.add, field.sub, field.mul
    scales = [one]
    for _ in range(m):
        scales.append(mul(scales[-1], t))
    phi = scales[-1]
    neg_phi = sub(z, phi)
    neg_reciprocal = sub(one, phi)
    points, edges = [], []

    def difference(p, q):
        return tuple(sub(a, b) for a, b in zip(p, q))

    def add_edge(u, v, slope):
        edges.append((u, v, slope))

    for i, (origin_x, origin_y) in enumerate(offsets):
        comparator = i == m
        height = neg_reciprocal if comparator else t
        fourth = sub(one, height)
        for a, b in ((z, z), (one, z), (one, height), (fourth, height)):
            points.append((add(field.constant(origin_x), mul(scales[i], a)),
                           add(field.constant(origin_y), mul(scales[i], b))))
        for u, v, slope in ((0, 1, z), (1, 2, None), (2, 3, z),
                            (0, 2, height), (1, 3, sub(z, one))):
            add_edge(4*i + u, 4*i + v, slope)

    for i in range(m + 1):
        successor = (i + 1) % (m + 1)
        out_pair = (4*i + 2, 4*i + 3) if i == m else (4*i + 3, 4*i + 2)
        in_pair = (4*successor, 4*successor + 1)
        left, right = neg_phi, t if successor == m else neg_reciprocal
        inverse = field.inverse(sub(left, right))
        connectors = []
        for out, incoming in zip(out_pair, in_pair):
            p, q = points[out], points[incoming]
            numerator = add(sub(q[1], p[1]), sub(mul(left, p[0]), mul(right, q[0])))
            x = mul(numerator, inverse)
            y = add(p[1], mul(left, sub(x, p[0])))
            connector = len(points)
            points.append((x, y))
            connectors.append(connector)
            add_edge(out, connector, left)
            add_edge(connector, incoming, right)
        output = difference(points[out_pair[1]], points[out_pair[0]])
        incoming = difference(points[in_pair[1]], points[in_pair[0]])
        mid = difference(points[connectors[1]], points[connectors[0]])
        assert output == incoming == mid and mid[1] == z
        add_edge(*connectors, z)
    return points, edges


def verify(field, points, edges):
    sub, mul, z = field.sub, field.mul, field.zero
    if len(set(points)) != len(points):
        return False
    for u, v, slope in edges:
        p, q = points[u], points[v]
        dx, dy = (sub(a, b) for a, b in zip(q, p))
        assert (dx == z) if slope is None else (dx != z and dy == mul(dx, slope))
        axis = int(dx == z)
        direction = field.sign((dx, dy)[axis])
        for w, r in enumerate(points):
            if w in (u, v):
                continue
            if field.sign(sub(r[axis], p[axis])) != direction:
                continue
            if field.sign(sub(q[axis], r[axis])) != direction:
                continue
            if mul(dx, sub(r[1], p[1])) == mul(dy, sub(r[0], p[0])):
                return False
    return True


def main():
    for m in (1, 2, 4):
        field = RingField(m)
        offsets = [(100*i, 31*i*i) for i in range(m + 1)]
        points, edges = construct(field, offsets)
        assert verify(field, points, edges)
        assert len(points) == 6 * (m + 1) and len(edges) == 10 * (m + 1)
        degrees = [0] * len(points)
        for u, v, _ in edges:
            degrees[u] += 1
            degrees[v] += 1
        assert max(degrees) == 4
        assert len({slope for _, _, slope in edges}) == 6
        print(f"m={m}: {len(points)} vertices, {len(edges)} edges, "
              f"6 slopes in degree {field.degree}; offsets {offsets}")


if __name__ == "__main__":
    main()
