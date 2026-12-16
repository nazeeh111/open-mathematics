"""Mixed Williams columns, including an exhaustive exact-cover test at p=17."""
from collections import Counter
from itertools import combinations
from math import isqrt

def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def orders(p):
    # List the arguments in rank order before deletion.
    a = [0]
    for x in range(1, (p+1)//2):
        a.extend([p-x, x])
    for b, t in enumerate(a):
        f = [None]*p
        for rank, x in enumerate(a[:b]+a[b+1:]):
            f[(x-t) % p] = rank
        assert f[0] is None and sorted(f[1:]) == list(range(p-1))
        yield f


def profile(p, f, c):
    return sum(abs(f[i]-f[c*i % p]) for i in range(1,p))


def two_ratios():
    checked = 0
    gaps = {
        23: [22,6,2,10,30,58,42,34,2,2,46,2],
        29: [14,6,2,16,12,4,22,14,10,24,24,2,24,2,2]
    }
    for p in range(5, 300, 6):
        if not prime(p):
            continue
        n = p-1
        a = (p*n-2)//3
        profiles = list(orders(p))
        if p in (5,11):
            f = profiles[1 if p==5 else 2]
            assert {profile(p, f, c) for c in range(2,p)} == {a,a+2}
            continue
        for i, f in enumerate(profiles):
            b = min(i, n-i)
            assert f[1:] == [n-1-profiles[n-i][p-x] for x in range(1,p)]
            d = {c:profile(p, f, c) for c in (2,3,-1,-2,-3,-4)}
            h = max(0,b-p//3)
            diff = 3*d[3]-2*d[-2]
            assert diff == (p*p-1)//3 - 2*(b%3) + 2*(h%2)
            assert diff-a-6 >= (p-29)//3
            if p == 23:
                assert sum(w*(a-d[-k]) for k,w in enumerate((3,20,30,2),1)) == gaps[p][b]
            if p == 29:
                assert 2*(d[2]-a-2)+11*(d[3]-a-2)+9*(a-d[-2]) == gaps[p][b]
            checked += 1

        # Perturb the comparison table, then test the ordinary-distance
        # bound on a Latin square with no model assumptions.
        for reverse in (False, True):
            L = [[(r+s) % n for s in range(n)] for r in range(n)]
            Q = [[profiles[(7*s+1)%p][(s+1)*pow(r+1, -1 if s%2 else 1, p)%p]
                  for s in range(n)] for r in range(n)]
            if reverse:
                Q = [[n-1-y if s%3 else y for s,y in enumerate(row)] for row in Q]
            edit = sum(abs(x-y) for A,B in zip(L,Q) for x,y in zip(A,B))
            for c in (3,-2):
                def along(X):
                    return sum(abs(x-y) for r in range(1,p)
                               for x,y in zip(X[r-1],X[c*r%p-1]))
                assert along(Q) == sum(profile(p, profiles[(7*s+1)%p], c) for s in range(n))
                assert abs(along(Q)-along(L)) <= 2*edit
            triple = sum((n-d)*abs(6*d*(n-d)-n*p) for d in range(1,n))
            assert 3*(3*triple-4*n*(n-1)+20*edit) >= 2*n*(p-29)
    print("Two-ratio inequalities and reflection checks on", checked, "profiles.")


def all_covers():
    p, n = 17, 16
    grid = list(orders(p))
    # Keep the candidate indexed by (b, sign, multiplier).
    columns = [tuple(f[u*pow(r,e,p)%p] for r in range(1,p))
               for f in grid for e in (1,-1) for u in range(1,p)]
    count = len(columns)
    assert count == len(set(columns)) == 544
    cells = [0]*(n*n)
    masks = []
    for i,col in enumerate(columns):
        mask = 0
        for r,x in enumerate(col):
            cell = r*n+x
            cells[cell] |= 1 << i
            mask |= 1 << cell
        masks.append(mask)
    full = (1 << count)-1
    compatible = []
    for col in columns:
        others = full
        for r,x in enumerate(col):
            others &= ~cells[r*n+x]
        compatible.append(others)
    totals = Counter()
    incidence = Counter()

    def visit(live, free, chosen):
        if not free:
            square = [columns[i] for i in chosen]
            assert len(square)==n
            rows = list(zip(*square))
            assert all(len(set(row)) == n for row in rows)
            distances = [sum(abs(x-y) for x,y in zip(i,j)) for i,j in combinations(rows,2)]
            assert len(distances) == 120
            violation = sum(max(0,90-d,d-92) for d in distances)
            totals[violation] += 1
            for i in chosen:
                incidence[i] += 1
            return
        if live.bit_count() < n-len(chosen):
            return
        best = count+1
        left = free
        while left:
            bit = left & -left
            left ^= bit
            choices = live & cells[bit.bit_length()-1]
            size = choices.bit_count()
            if not size:
                return
            if size < best:
                best, branch = size, choices
        while branch:
            bit = branch & -branch
            branch ^= bit
            i = bit.bit_length()-1
            visit(live & compatible[i], free ^ masks[i], chosen+[i])

    # Run without first-column normalization. Recover every normalized
    # count in the paper by inspecting the incidences of the covers.
    visit(full, (1 << (n*n))-1, [])
    normalized = [incidence[2*n*b] for b in range(9)]
    assert normalized == [3,3,2,2,3,2,2,2,2]
    assert all(incidence[i] == normalized[min(i//32,16-i//32)] for i in range(count))
    assert sum(totals.values()) == 80 and min(totals) == 16 and totals[16] == 4
    print("All 80 covers checked on 120 pairs each, minimum violation", min(totals))
    print("Normalized cover counts", normalized)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    two_ratios()
    all_covers()
