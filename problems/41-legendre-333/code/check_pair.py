"""Independent certificate checker. Input is JSON [row, row]. Exit 0 only for a pair."""
import json
import sys


def all_lags(a, b):
    if len(a) != len(b):
        raise ValueError("unequal lengths")
    n = len(a)
    return [sum(a[i]*a[(i+s) % n] + b[i]*b[(i+s) % n] for i in range(n))
            for s in range(n)]


def check(data, n=333):
    if (type(data) is not list or len(data) != 2 or
            any(type(x) is not list or len(x) != n for x in data) or
            any(type(t) is not int or t not in (-1, 1) for x in data for t in x)):
        raise ValueError(f"expected two arrays of {n} integer signs")
    a, b = data
    p = all_lags(a, b)
    sums = [sum(a), sum(b)]
    errors = [s for s in range(1, n) if p[s] != -2]
    return dict(accepted=(sums == [1, 1] and not errors and p[0] == 2*n),
                sums=sums, correlations=p, failed_lags=errors)


def selftest():
    x = [1, -1, -1, 1, 1]
    y = [1, -1, 1, -1, 1]
    if not check([x, y], 5)["accepted"]:
        raise RuntimeError("positive control")
    if check([x, x], 5)["accepted"] or check([x, [-i for i in y]], 5)["accepted"]:
        raise RuntimeError("lag or sum control")
    for bad in ([[1.0]*333]*2, [[True]*333]*2, [x, y], [[1]*332]*2):
        try:
            check(bad)
        except ValueError:
            continue
        raise RuntimeError("domain control")
    print("checker controls passed")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        selftest()
    else:
        if len(sys.argv) != 2:
            raise SystemExit("usage: python3 check_pair.py PAIR.json")
        with open(sys.argv[1], encoding="utf8") as src:
            report = check(json.load(src))
        print(json.dumps(report))
        raise SystemExit(0 if report["accepted"] else 1)
