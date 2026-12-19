"""Exact checks for the projection argument. Python 3.11+, standard library."""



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


def main():
    rows = set()
    examined = 0
    print("Checking all sorted weight partitions in order 21")
    for q in range(2, 42 // 5):
        for h in range(q + 1):
            for a in range(1, min(21, 2 + 2*q + h)):
                d, k, w = 42 - 5 - 5*q - h, 21 - a, 42 - a - h
                if d < k:
                    continue
                test = (w >= 9 if k == 1 else
                        any(allowed(k, d-k, w, r, u, 9, 12)
                            for r in range(1, w + 1) for u in range(1, r + 1)))
                count = 0
                for weights in parts(w, d):
                    examined += 1
                    if direct(weights, k, 9, 12):
                        count += 1
                        if q == 4:
                            check(weights == (1,) + (2,)*(d-1), weights)
                check(test == (count > 0), (q, h, a, count, test))
                if count:
                    rows.add((q, h, a))
                    print("q, h, a", (q, h, a), "partitions", count)
    expected = {(2, h, a + h) for h in range(3) for a in (4, 5)}
    expected.update((4, h, 9 + h) for h in range(5))
    check(rows == expected, rows)
    print("All tests passed on", examined, "partitions")


if __name__ == "__main__":
    main()
