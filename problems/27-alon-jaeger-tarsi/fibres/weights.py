"""Exact projection and line-coefficient checks, Python 3.11+."""

from collections import Counter


def require(proposition, detail):
    if not proposition:
        raise ArithmeticError(detail)


def parts(total, length, low=1):
    if length == 1:
        if total >= low:
            yield (total,)
        return
    for first in range(low, total//length + 1):
        for rest in parts(total-first, length-1, first):
            yield (first,) + rest


def test(p, k, D=8, B=12):
    c = len(p)-k
    return (sum(p[:c+1]) >= D
            and (k < 2 or sum(p[:c+2]) >= B)
            and (k < 5 or c < 2 or sum(p[:c-2])+p[c+3]+p[c+4] >= D))


def profiles():
    seen = Counter()
    total = 0
    for q in range(2, 8):
        for h in range(q+1):
            d = 39-5*q-h
            for a in range(1, min(22, 2+2*q+h)):
                k = 22-a
                if d < k:
                    continue
                for p in parts(44-a-h, d):
                    total += 1
                    if not test(p, k):
                        continue
                    seen[q,h,a] += 1
                    if q == 4:
                        u = a-h-6
                        allowed = [(1,)*u+(2,)*(d-u)]
                        if u == 3:
                            allowed.append((1,)*4+(2,)*(d-5)+(3,))
                        require(p in allowed, (q,h,a,p))
    expected = {(2,h,t+h) for h in range(3) for t in (3,4,5)}
    expected.update((4,h,t+h) for h in range(5) for t in (8,9))
    require(set(seen) == expected, seen)
    print("Sorted partitions", total, "surviving triples", len(seen))
    for key, count in sorted(seen.items()):
        print(key, count)


def coefficient(powers):
    """Coefficient of X^4 Y^4 in eight factors X+aY."""
    require(sum(powers) == 8, powers)
    poly = [1]
    for a, power in enumerate(powers):
        for _ in range(power):
            x, y = [0]+poly, [a*c for c in poly]+[0]
            poly = [(u+v) % 5 for u, v in zip(x, y)]
    return poly[4]


def rank(rows):
    a = [list(row) for row in rows]
    pivots = 0
    for j in range(5):
        for i in range(pivots, len(a)):
            if a[i][j] % 5:
                a[i], a[pivots] = a[pivots], a[i]
                v = a[pivots]
                for l in range(pivots+1, len(a)):
                    w = a[l]
                    a[l] = [(v[j]*x-w[j]*y) % 5 for x, y in zip(w, v)]
                pivots += 1
                break
    return pivots


def lines():
    for i in [1, 4]:
        for j in [2, 3]:
            p = [0, 2, 2, 2, 2]
            p[i], p[j] = 1, 3
            require(coefficient(p), p)
    table = dict(zip(["12222", "21222", "22122", "22212", "22221",
                      "31122", "31212", "31221", "32112", "32121", "32211"],
                     ["33333"]*5 + ["20233", "22303", "21331",
                                     "23113", "23032", "23320"], strict=True))
    rows = []
    for string, result in table.items():
        p = list(map(int, string))
        row = []
        for i in range(5):
            u = p.copy()
            u[i] -= 1
            row.append(p[i]*coefficient(u) % 5)
        require(row == list(map(int, result)), (p, row))
        rows.append(row)
    require(rank(rows) == 3, rows)
    require(all(rank([rows[0], v]) == 2 for v in rows[5:]), rows)
    print("Four-direction tests 4, five-direction rows", len(rows), "rank", rank(rows))


def fourier():
    require(120*(54**8+21**8) < 100**8, "denominator")
    for n in range(7,11):
        for t in range(n+1):
            r = n-t
            require(10000*(54**r*21**t+54**t*21**r)
                    <= (10+3*(r-t)**2)*100**n, (r,t))
    chi = (0,1,-1,-1,1)
    for c in range(1,5):
        require(sum(chi[i]*chi[(i+c) % 5] for i in range(5)) == -1, c)
    print("Fourier majorants 38, correlation identities 4")


if __name__ == "__main__":
    profiles()
    lines()
    fourier()
