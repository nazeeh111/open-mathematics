"""Exact stopped-state test on synthetic history-dependent binary trees."""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("Run without -O")

def verify(k, m, seed):
    z = neg = total = drift = stops = Q()
    caps = 0
    def walk(j, B, u, w, code, active):
        nonlocal z, neg, total, drift, stops, caps
        X = B - m*u
        alpha = Q(1 + (code*13 + seed) % 11, 12)
        d = (1-alpha) * Q(1 + (7*code + seed*3) % 15, 16)
        if active and (not j or not B or u <= d):
            total += w * X
            neg += w * max(-X, 0)
            stops += w
            active = False
            caps += int(j > 0 and B > 0)
        if not j:
            return
        if not B:
            z += w*u
            return
        p = min(u, d)
        rho = alpha/(1-p)
        u1 = (u-p)*rho/alpha
        u0 = (u-p)*(1-rho)/(1-alpha)
        if active:
            beta = m*d - (1-alpha)
            chi = m*d*(u-d)/((1-d)*(1-alpha))
            assert B-m*u1 == X+beta+(1-chi)*(1-alpha)
            assert B-1-m*u0 == X+beta-(1-chi)*alpha
            drift += w*beta
        else:
            assert u1 == u0 == 0
        walk(j-1, B, u1, w*alpha, code*2+1, active)
        walk(j, B-1, u0, w*(1-alpha), code*2, active)
    walk(k, m, Q(1), Q(1), 1, True)
    assert stops == 1 and m*z <= neg and total == drift
    return caps, int(m*z < neg)

cases=[verify(k,m,seed) for k in range(1,6) for m in range(2,7) for seed in range(3)]
print(len(cases), 'exact history-dependent examples,', sum(x for x,y in cases), 'cap stops,',sum(y for x,y in cases), 'strict stopped bounds')
