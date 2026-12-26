"""Enumerate sorted weights using both support bounds and the two-row projection."""
from collections import Counter


def profiles(n, b, q):
    total = 2*n+b

    def visit(k, r, budget, p):
        j = len(p)
        c = r-k
        if j == c+1 and sum(p) < 8:
            return
        if j == c+2 and sum(p) < 12:
            return
        if k >= 5 and c >= 2 and j == c+5 and sum(p[:c-2])+p[-2]+p[-1] < 8:
            return
        if j == r:
            yield k, c, p
            return
        for i in range(p[-1] if p else 1, 1+budget//(r-j)):
            yield from visit(k, r, budget-i, p+(i,))

    for h in range(q+1):
        for a in range(1, min(1+2*q+h, n-1)+1):
            k = n-a
            for r in range(k, total-4-5*q-h):
                yield from visit(k, r, total-a-h, ())


def check(n, q, k, c, p):
    s, t = p.count(1), p.count(2)
    e = sum(p)-2*len(p)+s
    if n == 17:
        if q == 3:
            return (k >= 7 and 4 <= c <= 6 and 2*c-9+e <= s <= 2*c-8
                    and t >= {4: {0: 10}, 5: {1: 11, 2: 9}, 6: {3: 10, 4: 8}}[c][s])
        return q == 4 and ((k == 5 and c == 3 and p == (2,)*3+(3,)*5)
                           or (k == 4 and c == 2 and p[:5] == (3,)*5 and p[-1] <= 4)
                           or (k == 4 and c == 3 and ''.join(map(str, p)) in
                               ('1233333', '2223333', '1333333',
                                '2233333', '1233334', '2223334')))
    if q == 2:
        return 10 <= c <= 13 and k >= 15 and sum(p) <= 2*k+6
    if q == 3:
        if c == 10:
            return k >= 12 and sum(p) <= 2*k+8 and (
                s >= 14 or (s == 13 and t >= 8) or (s == 12 and t >= 10))
        return 4 <= c <= 9 and 12 <= k <= 15 and s == 2*c-8 and e == 0
    if q == 4:
        return (k >= 9 and 4 <= c <= 7 and 2*c-10+e <= s <= 2*c-8
                and t >= {4: 11, 5: 14-2*s, 6: 17-2*s, 7: 20-2*s}[c])
    if q != 5 or k < 6:
        return False
    if c == 3:
        return p == (2,)*3+(3,)*6
    if c != 4:
        return False
    if s:
        return k == 6 and 1 <= s <= 3 and p == (1,)*s+(2,)*(6-2*s)+(3,)*(4+s)
    if t >= 9:
        return e <= 4
    if t == 8:
        return max(p) <= 5 and e <= 4
    if t == 7:
        return p.count(3) >= 2 and max(p) <= 4
    return t == 6 and p == (2,)*6+(3,)*4


if __name__ == "__main__":
    for n, b, last in [(17, 2, 4), (22, 1, 5)]:
        for q in range(2, last+1):
            counts = Counter()
            for k, c, p in profiles(n, b, q):
                if not check(n, q, k, c, p):
                    raise ArithmeticError((n, q, k, c, p))
                counts[c] += 1
            print(n, q, sum(counts.values()), sorted(counts.items()))
