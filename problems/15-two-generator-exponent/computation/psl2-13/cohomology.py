"""Exact H1(PSL2(13), Sym^10(F13^2)) by all positive Cayley edges.

Python standard library only. A cocycle is represented by the 22 coordinates
of its values on two upper/lower transvections. No group presentation or
cohomology database is assumed.
"""
from math import comb

P = 13
DIM = 11
UPPER = (1, 1, 0, 1)
LOWER = (1, 0, 1, 1)
IDENTITY = (1, 0, 0, 1)


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    z = ((a*e+b*g) % P, (a*f+b*h) % P,
         (c*e+d*g) % P, (c*f+d*h) % P)
    return min(z, tuple((-t) % P for t in z))


def symmetric_tenth(g):
    """Right-action rows on X^(10-j)Y^j by linear substitution."""
    a, b, c, d = g
    out = []
    for j in range(DIM):
        row = [0] * DIM
        for r in range(11-j):
            for s in range(j+1):
                coefficient = (comb(10-j, r) * pow(a, 10-j-r, P) * pow(b, r, P)
                               * comb(j, s) * pow(c, j-s, P) * pow(d, s, P))
                row[r+s] = (row[r+s] + coefficient) % P
        out.append(row)
    return out


class RowSpace:
    def __init__(self):
        self.pivots = {}

    def insert(self, row):
        row = [x % P for x in row]
        for k, known in self.pivots.items():
            if row[k]:
                scale = row[k]
                row = [(x-scale*y) % P for x, y in zip(row, known)]
        if any(row):
            k = next(j for j, x in enumerate(row) if x)
            scale = pow(row[k], -1, P)
            self.pivots[k] = [(scale*x) % P for x in row]


def main():
    generators = (UPPER, LOWER)
    actions = [symmetric_tenth(g) for g in generators]
    elements = [IDENTITY]
    values = {IDENTITY: [[0]*DIM for _ in range(2*DIM)]}
    equations = RowSpace()
    edges = 0
    for g in elements:
        for t, s in enumerate(generators):
            h = multiply(g, s)
            old = values[g]
            new = [[sum(old[i][k]*actions[t][k][j] for k in range(DIM)) % P
                    for j in range(DIM)] for i in range(2*DIM)]
            for j in range(DIM):
                new[t*DIM+j][j] = (new[t*DIM+j][j]+1) % P
            if h not in values:
                values[h] = new
                elements.append(h)
            else:
                for j in range(DIM):
                    equations.insert([new[i][j]-values[h][i][j] for i in range(2*DIM)])
            edges += 1
    principal = RowSpace()
    for i in range(DIM):
        row = [actions[t][i][j]-int(i == j)
               for t in range(2) for j in range(DIM)]
        assert all(sum(x*y for x, y in zip(row, equation)) % P == 0
                   for equation in equations.pivots.values())
        principal.insert(row)
    z1 = 2*DIM-len(equations.pivots)
    b1 = len(principal.pivots)
    assert (len(elements), edges, z1, b1) == (1092, 2184, 12, 11)
    print('PSL2(13) elements:', len(elements))
    print('Positive Cayley edges:', edges)
    print('Cocycle equation rank:', len(equations.pivots))
    print('dim Z1:', z1)
    print('dim B1:', b1)
    print('dim H1:', z1-b1)


if __name__ == '__main__':
    main()
