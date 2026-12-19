"""Exact checks for the projection argument. Python 3.11+, standard library."""

from itertools import combinations, permutations, product


def check(ok, obj):
    if not ok:
        raise ArithmeticError(obj)


def parts(total, length, low=1):
    if length == 0:
        if not total:
            yield ()
    elif length == 1:
        if total >= low:
            yield (total,)
    else:
        for first in range(low, total // length + 1):
            for rem in parts(total - first, length - 1, first):
                yield (first,) + rem


def allowed(k, c, w, r, u, distance, pencil):
    plane = k >= 5 and c >= 2
    t = max(0, (distance + 1 - (c - 2)*u - 2*r) // 2) if plane else 0
    return (distance <= (c + 1) * r and pencil <= (c + 2) * r
            and distance + (k - 1) * r + (k - 4) * t <= w
            and pencil + (k - 2) * r + (k - 4) * t <= w
            and (not plane or ((c - 2)*u + 3*r >= distance and
                              distance + 3*u + (k - 3)*r + (k - 5)*t <= w)))


def direct(p, k, distance, pencil):
    c = len(p) - k
    if sum(p[:c + 1]) < distance or (k >= 2 and sum(p[:c + 2]) < pencil):
        return False
    if c >= 2 and k >= 5:
        if sum(p[:c - 2]) + p[c + 3] + p[c + 4] < distance:
            return False
    return True


def table(n, b, distance, pencil, expected):
    m = 2*n + b
    rows = {}
    count = 0
    for q in range(2, m // 5):
        for h in range(q + 1):
            for a in range(1, min(n, 2 + 2*q + h)):
                d, k, w = m - 5 - 5*q - h, n - a, m - a - h
                c = d - k
                if c < 0:
                    continue
                test = (w >= distance if k == 1 else
                        any(allowed(k, c, w, r, u, distance, pencil)
                            for r in range(1, w + 1) for u in range(1, r + 1)))
                surviving = []
                for p in parts(w, d):
                    count += 1
                    if direct(p, k, distance, pencil):
                        check(test, (n, b, a, q, h, p))
                        surviving.append(p)
                check(test == bool(surviving), (q, h, a, test, len(surviving)))
                if test:
                    rows[q, h, a] = surviving
                    if c == 2:
                        check(all(p in ((2, 3, 3, 3, 3, 3), (2, 3, 3, 3, 4),
                                        (3, 3, 3, 3, 3), (3, 3, 3, 3, 3, 3))
                                  for p in surviving), surviving)
                    if c in (9, 10):
                        check(min(p.count(1) for p in surviving) >= c + (3 if c == 9 else 5),
                              (n, c, surviving))
    check(list(rows) == expected, (n, b, list(rows)))
    print((n, b), "profiles", count, "surviving rows",
          [(row, len(ps)) for row, ps in rows.items()])


def list_sums(profile):
    # Every two- or three-element subset of F5 is an arithmetic
    # progression. Up to translation and reversal the step is 1 or 2.
    # A four-element subset is a translate of {0,1,2,3}.
    rays = [(0, 1)] + [(1, t) for t in range(5)]
    # When there are five directions, a linear change puts the
    # missing direction last, and the orders below account for all assignments.
    count = 0
    for sizes in set(permutations(profile)):
        for steps in product(*[(1,) if b == 1 else (1, 2) for b in sizes]):
            S = {(0, 0)}
            for (x, y), b, step in zip(rays, sizes, steps):
                S = {((v + x*a*step) % 5, (w + y*a*step) % 5)
                     for v, w in S for a in range(5 - b)}
            check(len(S) == 25, (profile, sizes, steps, S))
            count += 1
    print("Forbidden multiplicities", profile, "tests", count)


def plane():
    torus = [(1, a, b) for a, b in product(range(1, 5), repeat=2)]
    def ok(u, v):
        return any(sum(a*b for a, b in zip(t, u)) % 5 == 0 and
                   sum(a*b for a, b in zip(t, v)) % 5 == 0 for t in torus)
    hit = {(u, v) for u, v in combinations(torus, 2) if ok(u, v)}
    for sample in combinations(torus, 5):
        check(any(pair in hit for pair in combinations(sample, 2)), sample)
    print("Five-point torus sets", sum(1 for _ in combinations(torus, 5)))


def main():
    table(13, 2, 8, 10, [(3, 2, 9), (3, 3, 10)])
    table(16, 1, 9, 11, [])
    table(17, 1, 9, 11, [(4, 4, 13)])
    table(18, 0, 9, 11, [])
    table(19, 0, 9, 11, [(2, 0, 5), (2, 1, 6), (2, 2, 7)])
    table(20, 0, 9, 12, [(2, 0, 5), (2, 1, 6), (2, 2, 7)])
    for s in ('12333', '22233', '223333'):
        list_sums(tuple(map(int, s)))
    plane()


if __name__ == '__main__':
    main()
