"""Exact tests of threshold differences over the Eisenstein integers."""
from math import comb
import json


def require(ok, data=None):
    if not ok:
        raise ArithmeticError(data)


# (a,b) stands for a+b*exp(pi*i/3).
zero, one, tip, bar = (0, 0), (1, 0), (0, 1), (1, -1)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c+b*d


def sq(x):
    a, b = x
    return a*a+a*b+b*b


def gate(k, ys):
    if k <= 0:
        return one
    p = [one]
    for y in ys:
        dp = [zero]*(len(p)+1)
        for j, v in enumerate(p):
            dp[j] = plus(dp[j], times(v, sub(one, y)))
            dp[j+1] = plus(dp[j+1], times(v, y))
        p = dp
    val = zero
    for v in p[k:]:
        val = plus(val, v)
    return val


def mixed_gap(c, k, ys):
    acc = zero
    for j in range(c+1):
        v = gate(k-j, ys)
        acc = plus(acc, times(((-1)**(c-j)*comb(c, j), 0), v))
    return acc


def verify_coefficients():
    checks = boxes = terminals = 0
    for m in range(2, 258):
        for k in range(1, (m+1)//2+1):
            q = k-1
            for c in range(m+1):
                t = max(0, 2*k-1-c)
                w = comb(c+t-1, q)
                # Squared lower bound for the diameter probe.
                num, den = w*w*3**t, 4**t
                if not c and k <= 2:
                    num = max(num, 3*den)
                require(num >= 2**q*den)
                checks += 1
                if m > 10:
                    continue
                # Sum the actual values over all corners, after pinning extras.
                diff = zero
                for j in range(t+1):
                    y = [tip]*j+[bar]*(t-j)+[zero]*(m-c-t)
                    a = mixed_gap(c, k, y)
                    diff = plus(diff, times(((-1)**(t-j)*comb(t, j), 0), a))
                expect = ((-1)**(c+t-k)*w, 0)
                for _ in range(t):
                    expect = times(expect, sub(tip, bar))
                require(diff == expect and sq(diff) == w*w*3**t)
                boxes += 1
                # Extra AND side experiments. Compare the terminal to 1.
                for a in range(m-c+1):
                    if m-c < k-1:
                        continue
                    p = max(0, a-k+1)
                    y = [one]*(k-1)+[zero]*(m-c-k+1-p)+[times(tip, tip)]*p
                    v = mixed_gap(c, k, y)
                    if not c:
                        v = sub(one, v)
                    require(sq(v) == 3**p)
                    terminals += 1
    return dict(all_widths=checks, explicit_corners=boxes, side_probes=terminals)


def templates():
    z = {}
    for name in ("switch", "majority"):
        def evaluate(t):
            if name == "switch":
                return times(t, gate(1, [t, t]))
            return gate(2, [t, t, t])
        d = sq(sub(evaluate(tip), evaluate(bar)))
        require(d == (12 if name == "switch" else 27))
        z[name] = d
    require(sq(tip) == sq(bar) == 1 and sq(sub(one, times(tip, tip))) == 3)
    return z


if __name__ == "__main__":
    print(json.dumps(dict(threshold=verify_coefficients(),
                          squared_diameters=templates()), indent=2, sort_keys=True))
