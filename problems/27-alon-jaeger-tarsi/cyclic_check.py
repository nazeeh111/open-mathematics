"""Small exact tests for the cyclic-flat criterion. Python 3.11+, no packages."""
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from functools import lru_cache


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def row_space(rows, p):
    """A basis with pivot ones and zeros at all other pivots."""
    pivots = {}
    for row in rows:
        v = tuple(a % p for a in row)
        for j, w in pivots.items():
            if v[j]:
                v = tuple((a - v[j]*b) % p for a, b in zip(v, w, strict=True))
        j = next((j for j, a in enumerate(v) if a), None)
        if j is not None:
            c = pow(v[j], -1, p)
            v = tuple(c*a % p for a in v)
            for h, w in pivots.items():
                if w[j]:
                    pivots[h] = tuple((a - w[j]*b) % p for a, b in zip(w, v))
            pivots[j] = v
    return pivots


def kernel(rows, n, p):
    pivots = row_space(rows, p)
    return [tuple(-pivots[t][j] % p if t in pivots else int(t == j)
                  for t in range(n)) for j in range(n) if j not in pivots]


def intersect(A, B, p):
    if not A or not B:
        return []
    # Solve for coefficients in A and B whose two vector sums add to zero.
    rels = kernel(zip(*(A+B)), len(A)+len(B), p)
    return [tuple(sum(c*d for c, d in zip(v, col)) % p
                  for col in zip(*A)) for v in rels]


def divided(n, i, subspace, p):
    """Divided powers via duality, including multiplicities >= p."""
    basis = list(subspace)
    d = len(basis)
    for j in range(n):
        e = tuple(int(j == k) for k in range(n))
        if len(row_space(basis+[e], p)) > len(basis):
            basis.append(e)
    check(len(basis) == n, 'basis extension')
    words = list(combinations_with_replacement(range(n), i))
    mat = []
    for word in words:
        # Coefficients of a product of linear forms in basis coordinates.
        poly = {(): 1}
        for j in word:
            nxt = {}
            for a, c in poly.items():
                for k, v in enumerate(basis):
                    if v[j]:
                        b = tuple(sorted(a+(k,)))
                        nxt[b] = (nxt.get(b, 0)+c*v[j]) % p
            poly = nxt
        mat.append([poly.get(w, 0) for w in words])
    return [(sum(j < d for j in w), col) for w, col in zip(words, zip(*mat))]


def invariants(matrix, p):
    n = len(matrix)
    eye = [tuple(int(j == k) for k in range(n)) for j in range(n)]
    V = eye + matrix
    U = [tuple(-a for a in row) for row in zip(*matrix)] + eye
    E = frozenset(range(2*n))
    check(len(row_space(matrix, p)) == n, 'singular matrix')

    @lru_cache(None)
    def rank(A):
        return len(row_space((V[j] for j in A), p))

    flats = []
    for s in range(1, 2*n):
        for labels in combinations(E, s):
            A = frozenset(labels)
            r = rank(A)
            if (r < s and r < n and all(rank(A-{j}) == r for j in A)
                    and all(rank(A | {j}) > r for j in E-A)):
                flats.append(A)
    data = {}
    for A in flats:
        h = sum(p-2 if e < n else 2 for e in A)
        c = rank(A) - (h+p-1)//p
        low = kernel([U[e] for e in E-A], n, p)
        high = kernel([V[e] for e in A], n, p)
        check(len(low) == len(A)-rank(A) and len(high) == n-rank(A), 'dimensions')
        data[A] = c, low, high
    result = []
    for i in range(1, n-1):
        spaces = {}
        for A, (c, low, high) in data.items():
            if c >= i:
                continue
            L, H = divided(n, i, low, p), divided(n, i, high, p)
            spaces[A] = [tuple(a*b % p for a in x for b in y)
                         for s, x in L for t, y in H if s+t > i+c]
        # Store coordinates in the ambient tensor space separately for
        # each target flag. Inclusions need no choice of quotient basis.
        terms = {(A,): space for A, space in spaces.items()}
        dims, ranks = [], []
        while terms:
            diffs = []
            for flag, basis in terms.items():
                for v in basis:
                    col = {}
                    for j in range(len(flag)):
                        face = flag[:j]+flag[j+1:]
                        sign = 1 if j % 2 == 0 else -1
                        col.update({(face, k): sign*a % p for k, a in enumerate(v) if a})
                    diffs.append(col)
            dims.append(len(diffs))
            ranks.append(sparse_rank(diffs, p))
            nxt = {}
            for flag, space in terms.items():
                for A, w in spaces.items():
                    if flag[-1] < A:
                        both = intersect(space, w, p)
                        if both:
                            nxt[flag+(A,)] = both
            terms = nxt
        hom = [a-b-c for a, b, c in zip(dims, ranks, ranks[1:]+[0])]
        check(all(h >= 0 for h in hom), 'chain dimensions')
        result.append((dims, ranks, hom))
    return len(flats), result


def sparse_rank(columns, p):
    ids, pivots = {}, {}
    for column in columns:
        v = {ids.setdefault(key, len(ids)): x for key, x in column.items()}
        while v:
            j = min(v)
            if j not in pivots:
                c = pow(v[j], -1, p)
                pivots[j] = {k: a*c % p for k, a in v.items()}
                break
            t = v[j]
            for k, a in pivots[j].items():
                b = (v.get(k, 0)-t*a) % p
                if b:
                    v[k] = b
                else:
                    v.pop(k, None)
    return len(pivots)


def per(rows, p):
    return sum(prod(row[j] for row, j in zip(rows, perm))
               for perm in permutations(range(len(rows)))) % p


def coefficient(A, S, J, p):
    n = len(A)
    cap = tuple(1+int(j in J) for j in range(n))
    poly = {(0,)*n: 1}
    for row in A + [A[j] for j in S]:
        nxt = {}
        for a, x in poly.items():
            for k, y in enumerate(row):
                if y and a[k] < cap[k]:
                    b = a[:k]+(a[k]+1,)+a[k+1:]
                    nxt[b] = (nxt.get(b, 0)+x*y) % p
        poly = nxt
    return poly.get(cap, 0)


def test(A, p, affine=True):
    n = len(A)
    flats, complexes = invariants(A, p)
    print('p', p, 'rows', A, 'cyclic flats', flats, 'dimensions, ranks, homology', complexes)
    check(all(not any(h) for _, _, h in complexes), 'homology not zero')
    pairs = []
    for r in range(n+1):
        for S, J in product(combinations(range(n), r), repeat=2):
            a = [tuple(x for j, x in enumerate(row) if j not in J)
                 for k, row in enumerate(A) if k not in S]
            if len(row_space(a, p)) == n-r and coefficient(A, S, J, p):
                pairs.append((S, J))
    check(pairs, 'no acceptable coefficient')
    check(any(per([A[j//2] for j in c], p)
              for c in combinations(range(2*n), n)), 'no permanent')
    images = {tuple(sum(a*b for a, b in zip(x, row)) % p for row in A)
              for x in product(range(1, p), repeat=n)}
    check(len(images) == (p-1)**n, 'torus injection')
    targets = product(range(p), repeat=n) if affine else [(0,)*n]
    # Input translations reduce a general affine instance to this test.
    for t in targets:
        check(any(all(u != v for u, v in zip(t, y)) for y in images), 'cover')
    print('pairs', len(pairs), 'first', pairs[0], 'permanent', per(A, p),
          'output targets', p**n if affine else 1)
    return flats, complexes


if __name__ == '__main__':
    H = [(1, 1), (1, -1)]
    double = [r+(0, 0) for r in H] + [(0, 0)+r for r in H]
    path = [(1, 1, 0), (1, 1, 1), (0, 1, 1)]
    flags = [(1, 0, 0, 0), (1, 1, 0, 0), (1, 0, 1, 0), (1, 1, 1, 1)]
    tris = [(1, 1, 0), (1, -1, 1), (2, -2, 1)]
    check(test(tris, 5) == (2, [([2], [2], [0])]), 'two triangles')
    check(per(tris, 5) == 0 and per([tris[j] for j in (0, 0, 2)], 5) == 2,
          'multiplicities')
    check(coefficient(tris, (0,), (0,), 5) == 3, 'specified coefficient')
    for p in (5, 7):
        check(test(H, p) == (0, []), 'uniform pair')
        check(test(path, p) == (4, [([4], [4], [0])]), 'four triangles')
        test(double, p)
        test(flags, p)
