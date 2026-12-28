"""Rational certificates for the four- and five-draw optima and the sorted split.

Python 3.10+, standard library only. No network, optional libraries or files.
All comparisons are exact. Decimal endpoints are rounded outwards.
"""
from fractions import Fraction as Q


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


# (slots, rejections), contact points and rewards (including escape).
# The last two lists are in billionths, in the order given in the paper.
CASES = {
    4: ([(1, 2), (1, 1), (2, 2), (2, 1)],
        [228508935, 388145069, 574338977, 676361901],
        [292757324, 379469495, 91930011, 287539483, 620530505]),
    5: ([(1, 3), (1, 2), (2, 3), (1, 1), (2, 2), (2, 1)],
        [110012158, 211760038, 342315532, 435615905, 541578840, 608266791],
        [294101965, 330456161, 355023547, 76955465, 107943476, 324035535, 568020988]),
}
X5 = [110012158043, 211760038417, 342315532339,
      435615905022, 541578839572, 608266791437]
SCALE = 10**32


def down(x):
    return Q((x * SCALE) // 1, SCALE)


def up(x):
    return -down(-x)


class Box:
    """Closed interval with endpoints on a grid. Every operation encloses."""

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        require(isinstance(lo, (Q, int)) and isinstance(hi, (Q, int)) and lo <= hi,
                "bad interval")
        self.lo, self.hi = down(lo), up(hi)

    def __add__(self, other):
        b = box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-box(other))

    def __rsub__(self, other):
        return box(other) - self

    def __mul__(self, other):
        b = box(other)
        terms = [v * w for v in (self.lo, self.hi) for w in (b.lo, b.hi)]
        return Box(min(terms), max(terms))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        require(b.lo > 0, "denominator")
        return self * Box(1 / b.hi, 1 / b.lo)

    def __rtruediv__(self, other):
        return box(other) / self

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "power")
        x = Box(1)
        for _ in range(n):
            x *= self
        return x

    def __str__(self):
        def show(x):
            a, b = divmod(abs(x), 10**10)
            return ("-" if x < 0 else "") + f"{a}.{b:010d}"
        return "[" + show(self.lo * 10**10 // 1) + ", " + show(-(-self.hi * 10**10 // 1)) + "]"

    def contains(self, x):
        return self.lo <= x <= self.hi


def box(x):
    return x if isinstance(x, Box) else Box(x)


def primitive(M, x):
    # CDF and truncated first moment of Beta(2,M).
    tail = (1 - x)**M
    return (1 - (1 + M*x)*tail,
            Q(2, M+2) * (1 - (1 + M*x + M*(M+1)//2*x*x)*tail))


def masses(M, a, b):
    ma, sa = primitive(M, a)
    mb, sb = primitive(M, b)
    return mb - ma, sb - sa, (mb - ma) - (sb - sa)


def equations(N, cells, data):
    """Flow equations followed by the mean and price equations."""
    M, size = N - 2, len(cells)
    x = [0] + data[:size]
    lam = data[size:]
    L, A, R, H = {}, {}, {}, {}
    for i, cell in enumerate(cells):
        L[cell], A[cell], R[cell] = masses(M, x[i], x[i+1])
        H[cell] = lam[0] + sum(lam[l]*x[l] for l in range(1, i+1))

    def value(j, b):
        return 0 if j == 0 else j + sum(H[j, h] for h in range(1, b+1))

    out = [L[j, b] - A.get((j+1, b), 0) - R.get((j, b+1), 0)
           for j, b in cells if (j, b) != (2, M)]
    out.append(1 - primitive(M, x[-1])[0] - R[1, 1] - 2*R[2, 1])
    out.append(lam[0] + sum(lam[i]*x[i] for i in range(1, size+1)) - 1)
    for i, (j, b) in enumerate(cells):
        out.append(sum(lam[i+1:]) - value(j, b-1) + value(j-1, b))
    require(len(out) == len(data), "square system")
    return out


def inverse(A):
    size = len(A)
    eye = [[Q(int(i == j)) for j in range(size)] for i in range(size)]
    rows = [a + e for a, e in zip(A, eye)]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [a / rows[j][j] for a in rows[j]]
        for i in range(size):
            if i != j:
                rows[i] = [a - rows[i][j]*b for a, b in zip(rows[i], rows[j])]
    B = [r[size:] for r in rows]
    require([[sum(a*b for a, b in zip(r, c)) for c in zip(*A)] for r in B] == eye,
            "inverse identity")
    return B


def solve(N, case):
    cells, x, lam = case
    M = N - 2
    require(N in (4, 5) and len(cells) == len(x) == 2*M and len(lam) == 2*M+1,
            "case length")
    require(set(cells) == {(j, b) for j in (1, 2) for b in range(1, M+1)}, "cells")
    rho = Q(1, 10**9)
    c = [i*rho for i in x + lam]
    require(all(rho < z < 1-rho for z in c), "not in the unit cube")
    fun = lambda y: equations(N, cells, y)
    cols = []
    for j in range(len(c)):
        def shifted(t):
            y = c[:]
            y[j] += t
            return fun(y)
        # Exact first derivative on every polynomial of degree at most five.
        diff = [[a-b for a, b in zip(shifted(t), shifted(-t))] for t in (1, 2, 3)]
        cols.append([(45*a-9*b+d)/60 for a, b, d in zip(*diff)])
    inv = inverse([list(r) for r in zip(*cols)])
    norm = max(sum(abs(z) for z in row) for row in inv)
    f = fun(c)
    offset = [sum(a*b for a, b in zip(row, f)) for row in inv]
    err = max(map(abs, offset))
    lip = 256 * rho * norm
    require(norm < 100 and err < 3*rho/5 and lip < Q(1, 30000), "contraction")
    require(err + lip*rho < rho, "self-map")
    # The root lies within lip*rho of the first Newton iterate.
    root = [Box(z - t - lip*rho, z - t + lip*rho) for z, t in zip(c, offset)]
    require(all(b.contains(0) for b in fun(root)), "root enclosure")
    ends = [Box(0)] + root[:len(cells)]
    require(all(a.hi < b.lo for a, b in zip(ends, ends[1:])), "contact order")
    require(ends[-1].hi < 1 and all(y.lo > 0 for y in root[len(cells):]), "positive prices")
    bands = {cell: (ends[i], ends[i+1]) for i, cell in enumerate(cells)}
    if N == 5:
        require(len(X5) == len(ends)-1, "contact count")
        for x, point in zip(ends[1:], X5):
            require(Q(point-1, 10**12) < x.lo <= x.hi < Q(point+1, 10**12),
                    "independent contact enclosure")
    mass = masses(M, *bands[2, M])[0]
    return 1/(N*mass), bands, norm, err


def isolate(f):
    """Bound the zero of an increasing function with interval parameters."""
    require(f(Q(0)).hi < 0 and f(Q(1)).lo > 0, "bracket")
    result = []
    for left in (True, False):
        a, b = Q(0), Q(1)
        for _ in range(58):
            mid = (a+b)/2
            y = f(mid)
            if (y.hi < 0 if left else y.lo <= 0):
                a = mid
            else:
                b = mid
        result.append(a if left else b)
    require(f(result[0]).hi < 0 and f(result[1]).lo > 0, "outward root")
    return Box(*result)


class Cell:
    """At five draws the conditional label is Beta(2,3) on [lo,hi]."""
    def __init__(self, band):
        self.lo, self.hi = band
        self.total, take, reject = masses(3, *band)
        self.alpha = take / self.total
        self.eta = reject / self.total
        require(0 < self.alpha.lo and self.alpha.hi < 1, "interior cutoff")

    def beta(self, u):
        def rows(t):
            return self.alpha*t**2, self.eta*Q(2, 3)*t**3
        t = isolate(lambda q: sum(rows(q)) - u)
        return t, *rows(t)

    def tails(self, t):
        # Integrate the transformed cutoff above t. Here m=2 and N=5.
        a, b = self.lo, self.hi
        t = box(t)
        if t.hi <= a.lo:
            return self.alpha, self.eta*Q(2, 3)
        require(t.lo > 0, "positive threshold")
        h = Box(max(a.lo, min(t.lo, b.lo)), max(a.hi, min(t.hi, b.hi)))
        d = (1-t)/t
        partial = Q(12, 5)*(h**5 - a**5)
        _, take, reject = masses(3, h, b)
        return ((take + d**2*partial)/self.total,
                Q(2, 3)*(reject + d**3*partial)/self.total)

    def top(self, u):
        t = isolate(lambda q: u - sum(self.tails(q)))
        a, b = self.tails(t)
        require((a+b-u).contains(0), "sorted real mass")
        return t, a, b


def replay(bands, rule):
    """Return expected loss, support slope and records keyed by virtual prefix."""
    table = {k: Cell(band) for k, band in bands.items()}
    trace = {}

    def visit(j, b, s, word):
        if not j:
            return Box(0), Box(0)
        if not b:
            return s, Box(1)
        cell = table[j, b]
        a, h = cell.alpha, cell.eta
        u = s - h/3
        require(u.lo > Q(1, 600), ("possible clipping", word, str(u)))
        t = Box(0)
        if "R" not in word:
            require(s.lo == s.hi == 1, "initial state")
            left, right = Box(1), Box(Q(2, 3))
        elif rule == "minimum":
            # Separate minima. They need not describe the same policy.
            _, take, _ = cell.top(1-s)
            _, _, reject = cell.top(u)
            left, right = 1-take/a, reject/h
        else:
            if rule == "sorted" or (rule == "last" and j == b == 1):
                t, take, reject = cell.top(u)
            else:
                t, take, reject = cell.beta(u)
            left, right = take/a, reject/h
        require(0 < left.lo <= left.hi <= 1 and 0 < right.lo <= right.hi <= 1, "row states")
        vl, gl = visit(j-1, b, left, word+"S")
        vr, gr = visit(j, b-1, right, word+"R")
        slope = Box(0)
        if rule == "sorted":
            require(gl.hi <= gr.lo, ("slope order", word))
            slope = t*gl + (1-t)*gr
        trace[word] = u, t, gl, gr, s, take if 'R' in word else a
        return a*vl + h*vr, slope

    require(rule in ("minimum", "beta", "last", "sorted"), "rule")
    loss, _ = visit(2, 3, Box(1), "")
    require(len(trace) == 9, "tree size")
    return loss, trace


def main():
    values = {}
    for N in (4, 5):
        r, bands, norm, err = solve(N, CASES[N])
        values[N] = r
        print(N, "draws", "inverse norm <", norm//1+1,
              "residual times 10^12 <", (err*10**12)//1 + 1)
        print("v", N, r)
    lo = replay(bands, "minimum")[1]
    optimum, opt = replay(bands, "sorted")
    print("History, least unclipped mass, optimal cutoff, two support slopes")
    for w in sorted(lo, key=lambda word: (len(word), word)):
        print(w or "root", lo[w][0], *opt[w][1:4])
    r = values[5]
    C = 2*(1-r)
    gains, visits = {}, {}
    for rule in ("beta", "last", "sorted"):
        loss, trace = (optimum, opt) if rule == 'sorted' else replay(bands, rule)
        gains[rule] = r + (C/3 - loss)/4
        print(rule, "terminal loss", loss, "guarantee", gains[rule])
        visits[rule] = trace
        print("SRR", "cut", trace["SRR"][1], "incoming", trace["SRR"][4],
              "pending takes", trace["SRR"][5])
    # The effect of sorting a final (1,1) decision on Bernoulli laws.
    cell = Cell(bands[1, 1])
    q = cell.alpha / (1 - cell.eta/3)
    require(Q(487921, 10**6) < q.lo < q.hi < Q(487922, 10**6), "example layer")
    for word in ("SRR", "RSR", "RRS"):
        u, z, _, _, s, old = visits["beta"][word]
        a, t, _, _, v, new = visits["last"][word]
        require(a.lo == u.lo and a.hi == u.hi and v.lo == s.lo and v.hi == s.hi,
                "same incoming state")
        low, high = (cell.alpha-new)/(1-s), (cell.alpha-old)/(1-s)
        left, right = old/u, new/u
        require(low.hi < high.lo and high.hi < q.lo and q.hi < left.lo
                and left.hi < right.lo and right.hi < 1, "conditional mean cutoffs")
        print(word, "loss at the example layer", (1-q)*(new-old))
        if word == "SRR":
            print("Four breakpoints", low, high, left, right)
    mid = (values[4]+values[5])/2
    print("midpoint", mid)
    print("drop", values[4]-values[5])
    rows = (r, gains["beta"], mid, gains["last"], gains["sorted"], Box(Q(9, 10)), values[4])
    require(all(x.hi < y.lo for x, y in zip(rows, rows[1:])), "strict comparison")
    for b, i in zip(rows[:5] + (rows[-1],),
                    (8918499087, 8993286780, 8993652126, 8994013446, 8997262650, 9068805166)):
        require(Q(i, 10**10) < b.lo <= b.hi < Q(i+1, 10**10), "published interval")
    for method, v in zip(("beta", "last", "sorted"), (4976, 5024, 5240)):
        share = (gains[method]-r)/(values[4]-r)
        require(Q(2*v-1, 20000) < share.lo <= share.hi < Q(2*v+1, 20000),
                "percentage rounding")
        print(method, "fraction recovered", share)
    print("All exact tests passed.")


if __name__ == "__main__":
    main()
