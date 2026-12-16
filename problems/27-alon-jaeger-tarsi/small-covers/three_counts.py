"""Integer bounds over F_5 for three surplus labels and the next two-surplus rank."""
from fractions import Fraction
from itertools import product
import json
from math import comb
from pathlib import Path


def kraw(n, i, a):
    return sum((-1)**h * 4**(i-h) * comb(a, h) * comb(n-a, i-h)
               for h in range(i+1))


# Entries are (length, rank, distance, target, scale, coefficients, bound).
# V means V_5 with W_n=0, W means W_n, and -W means minus W_n.
CASES = [
    (8, 5, 2, "-W", 9375, [-1605,370,-114,15,-11,0,0,1], Fraction(-1588, 3)),
    (10, 6, 2, "-W", 375000, [-40800,9780,-2648,585,-160,50,0,7], -1756),
    (13, 5, 7, "V", 1, [288,-150,20,-15,0,-1], 792),
    (15, 6, 8, "V", 3, [336,-406,46,-42,0,-3], Fraction(8344, 25)),
    (17, 7, 8, "W", 810000, [7600,-3608,1315,-201,132,0,9], Fraction(6322, 81)),
    (19, 8, 8, "V", 3041, [2949372,-957213,285190,-68214,22860,-3041,1794,0,112],
     Fraction(1062396, 3041)),
    (24, 11, 9, "V", 108277938704,
     [126992258800472,-34049670959720,7693857625610,-2154190145120,
      507659238788,-108277938704,47099071370,0,5210553920,506720604,
      351108927,0,10695690,0,1509963], Fraction(108635489882, 153107945)),
]


def ordinary(n, t, d, target, scale, coeff, bound):
    f = [sum(c*kraw(n, i, a) for i, c in enumerate(coeff)) for a in range(n+1)]
    if scale <= 0 or max(f[d:n]) > 0 or min(coeff[6:], default=0) < 0:
        raise ValueError("Signs")
    if target == "V":
        if coeff[5] != -scale:
            raise ValueError("Dual coefficient")
        scale *= 5**t
    elif coeff[5] < 0 or f[n] > (1 if target == "W" else -1)*scale:
        raise ValueError("Full-weight coefficient")
    value = Fraction(5**t * coeff[0] - f[0], scale)
    if value != bound:
        raise ValueError((n, value))
    print(n, t, d, target, ">=", value)


def histograms(mode, slope=2):
    if mode == 0:
        u, v = (1,0,1,1,1,1), (0,1,1,2,3,4)
    elif mode == 1:
        u, v = (1,1,0,0,1,1,1), (0,0,1,1,1,1,slope)
    elif mode == 2:
        u, v = (1,1,0,0,1,1,1), (0,0,1,1,1,2,3)
    l = len(u)
    words = [tuple((a*x+b*y) % 5 for x,y in zip(u,v))
             for a,b in product(range(5), repeat=2)]
    pivots = (0, v.index(1))
    result = set()
    for y in product(range(5), repeat=l-2):
        it = iter(y)
        w = tuple(0 if i in pivots else next(it) for i in range(l))
        h = [0]*(l+1)
        for z in words:
            h[sum((s+t) % 5 != 0 for s,t in zip(w,z))] += 1
        result.add(tuple(h))
    return result


def split(t, mode, hist, y):
    l = 6 if mode == 0 else 7
    m = 2*t+3-l
    d = l+1
    scale = 10**30
    zero, = (h for h in hist if h[0])
    I, J = range(l+1), range(m+1)
    if len(y) != (l+1)*(m+3) or any(type(x) is not int for x in y):
        raise ValueError("Multiplier format")
    K = [[kraw(l, i, a) for a in I] for i in I]
    L = [[kraw(m, j, b) for b in J] for j in J]
    Y = [y[i*(m+1):(i+1)*(m+1)] for i in I]
    p, q = y[-2*(l+1):-(l+1)], y[-(l+1):]
    total = 0
    for i in I:
        value, rem = divmod(5**t * sum(x*z for x,z in zip(K[i], zero)), 5**l)
        if rem:
            raise ValueError("Nonintegral margin")
        total += p[i]*value + q[i]*5**(t+3-l)*K[i][0]
    for a, b in product(I, J):
        if 0 < a+b < d:
            continue
        r = scale*int((a, b) == (l, m)) - p[a]
        r -= sum(Y[i][j]*K[i][a]*L[j][b] for i,j in product(I, J))
        total += r if a+b == 0 else min(0, r)*min(L[b][0], 5**t)
    for j, h in product(J, hist):
        if j == 0 and h != zero or j == 1 or 1 < j < 5 and any(h[:5-j]):
            continue
        r = sum((5**t*Y[i][j] - q[i])*h[i] for i in I)
        total += r if j == 0 else min(0, r)*min(L[j][0], 5**(t+1))
    floor = {(6,0):75, (7,0):150, (6,1):29, (6,2):25, (8,1):74, (8,2):4}
    if total <= scale*floor[t, mode]:
        raise ValueError((t, mode, total))
    print(t, l, mode, len(hist), "W >=", total, "/", scale)


if __name__ == "__main__":
    for case in CASES:
        ordinary(*case)
    data = json.loads(Path(__file__).with_name("three_local.json").read_text())
    for case_id in range(3):
        all_hist = histograms(case_id)
        if case_id == 1 and any(histograms(1, s) != all_hist for s in (3, 4)):
            raise ValueError("Slope changes the set of histograms")
        for rank in ((6, 7) if case_id == 0 else (6, 8)):
            length = 6 if case_id == 0 else 7
            split(rank, case_id, all_hist, data[f"{rank}-{length}-{case_id}"])
