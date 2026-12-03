"""Exact checks for the endpoint-orbit certificate. Run with Python 3."""
from itertools import combinations, permutations
from triangle_drift import cycle_counts


def ordered_edge(rows, u, v):
    return (u, v) if rows[u] >> v & 1 else (v, u)


def orbit_witnesses(rows):
    def arc(u, v):
        return rows[u] >> v & 1

    found = []
    for pair in combinations(range(len(rows)), 2):
        u, v = ordered_edge(rows, *pair)
        residual = sorted(set(range(len(rows))) - {u, v})
        group = []
        for f in permutations(residual):
            perm = dict(zip(residual, f))
            for reverse in (False, True):
                if all(arc(x, y) == (arc(perm[x], perm[y]) ^ reverse)
                       for x, y in combinations(residual, 2)):
                    group.append((perm, reverse))

        def score(x, y):
            return arc(u, x) * arc(y, v) - arc(v, x) * arc(y, u)

        if sum(score(i, i) for i in residual) >= 0:
            continue
        if all(sum(score(f[y], f[x]) if rev else score(f[x], f[y])
                   for f, rev in group) <= 0 for x in residual for y in residual):
            other = rows.copy()
            other[u] ^= 1 << v
            other[v] ^= 1 << u
            change = [y-x for x, y in zip(cycle_counts(rows)[3:], cycle_counts(other)[3:])]
            assert max(change) <= 0 and change[0] < 0
            found.append((u, v, change))
    return found


def paley(n):
    squares = {x*x % n for x in range(1, n)}
    return [sum(1 << j for j in range(n) if (j-i) % n in squares) for i in range(n)]


def extension(core, p, q):
    n = len(core)
    return [row | ((1-(p >> i & 1)) << n) | ((1-(q >> i & 1)) << (n+1))
            for i, row in enumerate(core)] + [p | (1 << (n+1)), q]


def kernels(core):
    n = len(core)
    by_length = [[[0]*n for _ in core] for _ in core]
    for x in range(n):
        def visit(y, used):
            by_length[used.bit_count()-1][x][y] += 1
            avail = core[y] & ~used
            while avail:
                bit = avail & -avail
                avail ^= bit
                visit(bit.bit_length()-1, used | bit)
        visit(x, 1 << x)
    coefficients = []
    for matrix in by_length:
        a, b, c = matrix[0][0], matrix[0][1], matrix[1][0]
        assert all(matrix[x][y] == (a if x == y else b if core[x] >> y & 1 else c)
                   for x in range(n) for y in range(n))
        coefficients.append((a,b,c))
    return coefficients


def test_core(n):
    core = paley(n)
    coefficients = kernels(core)
    good = strict = 0
    for p in range(1 << n):
        for q in range(1 << n):
            d = q.bit_count() - p.bit_count()
            h = sum((core[i] & q).bit_count() - ((q & ~(1 << i)) & ~core[i]).bit_count()
                    for i in range(n) if p >> i & 1)
            changes = [-a*d - (b+c)*(n-1)*d//2 - (b-c)*h for a,b,c in coefficients]
            if (n-1)*d > 2*abs(h):
                good += 1
                assert max(changes) < 0
            strict += max(changes) < 0
            if n == 3 or (p,q) in [(7,99), (5,31), (27,61)]:
                rows = extension(core, p, q)
                other = rows.copy()
                other[n] ^= 1 << (n+1)
                other[n+1] ^= 1 << n
                assert changes == [y-x for x,y in zip(cycle_counts(rows)[3:],cycle_counts(other)[3:])]
                if (p,q) == (7,99):
                    print('small-gap fixture', n, p, q, 'd,H', d, h, 'changes', changes)
    print('Paley core', n, 'attachments', 4**n, 'sufficient test', good, 'all lengths strict', strict)


if __name__ == '__main__':
    for rows in [[180,137,114,69,170,74,147,44], [134,108,184,113,35,193,21,90]]:
        print('ordered edges and changes', orbit_witnesses(rows))
    for n in (3, 7):
        test_core(n)
