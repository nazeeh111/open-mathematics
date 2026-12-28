"""Exact checks for adding one static threshold to a shortened rule.

The file split.py is a frozen copy of the preceding cutoff certificate.
This calculation uses only Python 3.10+ with its standard library.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256
from runpy import run_path


def need(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


HERE = Path(__file__).resolve().parent
split = HERE / "split.py"
need(sha256(split.read_text(encoding="utf-8").encode()).hexdigest()
     == "8f43f074cb7ae796805928eedd62d3f4c2d17d77f5a320657e32c2b2d8339c77",
     "wrong version of cutoff certificate")
old = run_path(str(split))
I = old["Box"]


def L(q):
    return q - q**3 + q**4/2


def slope(q):
    return (1-q)**2*(1+2*q)


def price(t):
    return 1/(1-t**2+t**3/2)


def tangent(t):
    v = price(t)
    b = (2*t-Q(3, 2)*t**2)*v**2
    return v-t*b, b


def inside(x, l, h, name):
    need(Q(l) < x.lo <= x.hi < Q(h), (name, str(x)))
    print(name, x)


def envelope(a, b):
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def tree():
    """One more step with the same rational inverse as in the earlier proof."""
    case = old["CASES"][5]
    r0, bands0, norm, err = old["solve"](5, case)
    cells, x, prices = case
    rho = Q(1, 10**9)
    center = [u*rho for u in x+prices]

    def residual(y):
        return old["equations"](5, cells, y)

    columns = []
    for i in range(len(center)):
        def point(a):
            y = center[:]
            y[i] += a
            return residual(y)
        diffs = [[a-b for a, b in zip(point(h), point(-h))] for h in (1, 2, 3)]
        columns.append([(45*a-9*b+c)/60 for a, b, c in zip(*diffs)])
    B = old["inverse"]([list(row) for row in zip(*columns)])
    need(norm == max(sum(map(abs, row)) for row in B), "inverse norm")

    def step(y):
        f = residual(y)
        return [v-sum(b*c for b, c in zip(row, f)) for v, row in zip(y, B)]

    theta = 256*rho*norm
    need(err+theta*rho < rho and theta < Q(4, 10**6), "contraction")
    radius = theta**2*rho
    root = [I(u-radius, u+radius) for u in step(step(center))]
    need(all(v.contains(0) for v in residual(root)), "solution check")
    ends = [I(0)] + root[:len(x)]
    bands = {cell: (ends[i], ends[i+1]) for i, cell in enumerate(cells)}
    for cell in cells:
        for inner, outer in zip(bands[cell], bands0[cell]):
            need(outer.lo <= inner.lo <= inner.hi <= outer.hi, "nested cutoffs")
    r = 1/(5*old["masses"](3, *bands[2, 3])[0])
    need(r0.lo < r.lo <= r.hi < r0.hi, "nested guarantee")
    return r, bands


def layers(bands, rule):
    """The ordered list contains (cutoff, expected visit count divided by 4)."""
    loss, trace = old["replay"](bands, rule)
    atoms = []
    for word, (u, t, gl, gr, s, A) in trace.items():
        weight = I(Q(1, 4))
        cell = (2, 3)
        for action in word:
            state = old["Cell"](bands[cell])
            j, b = cell
            if action == "S":
                weight *= state.alpha
                cell = j-1, b
            else:
                weight *= state.eta
                cell = j, b-1
        j, b = cell
        label = old["Cell"](bands[cell])
        alpha = label.alpha
        atoms.append((A/u, weight*u))
        if "R" in word:
            need(s.hi < 1, "missing completed row")
            atoms.append(((alpha-A)/(1-s), weight*(1-s)))
        else:
            need(s.lo == s.hi == 1, "initial state")
        if b == 1:
            # An arriving rejection begins the forced run, with one
            # fewer real draw if the skip is still due.
            atoms.append((I(1), weight*(j*label.eta-u+A)))
    need(len(atoms) == 20, "twenty contributions")
    need(all(Q("0.1") < t.lo <= t.hi <= 1 and w.lo > 0 for t, w in atoms), "atom range")
    return loss, atoms


def value(atoms, q):
    return sum(w*envelope(t, I(q)) for t, w in atoms)


def linear(atoms, lo, hi):
    below, above = I(0), I(0)
    for t, w in atoms:
        if t.hi < lo:
            below += w*t
        else:
            need(t.lo > hi, "cutoff inside contact interval")
            above += w
    return below, above


def stationary(s):
    """Locate the zero of L'(q)-s. L' is decreasing."""
    need(0 < s.lo <= s.hi < 1, "slope")
    ends = []
    for target in [s.hi, s.lo]:
        l, h = Q(0), Q(1)
        for _ in range(52):
            m = (l+h)/2
            if slope(m) > target:
                l = m
            else:
                h = m
        ends.append((l, h))
    lo, hi = ends[0][0], ends[1][1]
    need(slope(lo) > s.hi and slope(hi) <= s.lo, "root bracket")
    return I(lo, hi)


def peak(line, x):
    b, m = line
    z = stationary(x*m)
    h = b + m*z
    q = (z.lo+z.hi)/2
    near = L(q)-x*(b+m*q)
    upper = near+(slope(q)-x*m)*(z-q)
    return z, I(near.lo, upper.hi), h


def scaled_grid(atoms):
    # At q=i/100 the prophet tangent and the two bounds on the
    # policy are computed by rational arithmetic.
    return [value(atoms, Q(i, 100)) for i in range(101)]


def tangent_bound(i, q):
    t = Q(2*i+1, 200)
    return L(t) + slope(t)*(q-t)


def fixed(grid, g, cutoff):
    """Check that the worst ratio for the proposed mixture is its limit at 0."""
    alpha, lam = Q(99, 100), Q(1, 100)
    rate = alpha*g + lam/price(cutoff)
    need(cutoff >= Q(1, 10), "small layers")
    for i in range(10, 100):
        for j in (i, i+1):
            q = Q(j, 100)
            h = alpha*grid[j].lo + lam*min(cutoff, q)/price(cutoff)
            need(h > rate.hi*tangent_bound(i, q), ("fixed mixture", i, j))
    return rate


BANDS = [(20, 24), (55, 58)]


def mean_optimum(atoms, grid, rate):
    lines = [linear(atoms, Q(i, 100), Q(j, 100)) for i, j in BANDS]
    xl, xh = Q("1.09996071680"), Q("1.09996071697")
    for x, sign in [(I(xl), -1), (I(xh), 1)]:
        d = sign*(peak(lines[0], x)[1] - peak(lines[1], x)[1])
        need(d.lo > 0, ("peak crossing", str(d)))
    x = I(xl, xh)
    u, v = [peak(line, x) for line in lines]
    need(u[2].hi < v[2].lo, "growth order")
    for (root, level, h), (i, j) in zip((u, v), BANDS):
        need(Q(i, 100) < root.lo <= root.hi < Q(j, 100), "interior peak")
    # The maxima occur at 0 in the divided problem and only at the
    # two stated critical points in the undivided problem.
    a = 1-x*rate
    b = I(max(u[1].lo, v[1].lo), min(u[1].hi, v[1].hi))
    need(a.lo > 0 and b.lo > 0 and L(Q(1, 10))-xl*rate.lo/10 < b.lo, "first cell")
    # D_x on [0,1/10] equals a*q-q^3+q^4/2. Its value is at most a/10.
    need(a.hi/10 < b.lo, "small-layer residual")
    for i in range(10, 100):
        for j in (i, i+1):
            d = tangent_bound(i, Q(j, 100)) - xl*grid[j].lo
            need(d < a.lo*Q(j, 100), ("divided contact", i))
            if not any(l <= i < h for l, h in BANDS):
                need(d < b.lo, ("extra peak", i))
    t = b/a
    c, d = tangent(t)
    left, right = 1-c*rate-d*v[2], 1-c*rate-d*u[2]
    need(left.hi < 0 < right.lo and c.lo > 0 and d.lo > 0, "price slopes")
    mix = -left/(right-left)
    G = 1/(x + a*price(t))
    lam = 1-x*G
    inside(u[0], "0.21644139", "0.21644140", "First positive contact")
    inside(v[0], "0.56387534", "0.56387535", "Second positive contact")
    inside(x, "1.0999607167", "1.0999607170", "Base coefficient")
    inside(t, "0.1787890", "0.1787892", "Best mean cutoff")
    inside(lam, "0.0095860", "0.0095861", "Static probability for means")
    inside(G, "0.90040846", "0.90040847", "Best guarantee for means")
    inside(mix, "0.047", "0.049", "First contact share in the slope term")
    print("Left and right derivatives", left, right)


def smooth_price(r, c, z):
    # z lies below the separator. Thus the convex tail vanishes.
    S = slope(z)
    u = c/S
    t = (L(z)-z*S)/(1-S)
    m, d = tangent(t)
    theta = 1+(u-c)*price(t) - (r+u)*(m+d*L(z))
    G = (r+u)/(1+(u-c)*price(t))
    return theta, t, G, 1-G/(r+u)


def random_optimum(r, c, p):
    lo, hi = Q("0.419091518"), Q("0.419091520")
    need(p.lo > hi, "tail at contact")
    need(smooth_price(r, c, I(lo))[0].lo > 0, "left sign")
    need(smooth_price(r, c, I(hi))[0].hi < 0, "right sign")
    _, t, G, prob = smooth_price(r, c, I(lo, hi))
    inside(t, "0.2658534", "0.2658535", "Best randomized cutoff")
    inside(prob, "0.0051097", "0.0051098", "Static probability for randomized cutoffs")
    inside(G, "0.89992549", "0.89992550", "Best guarantee for randomized cutoffs")


def check_rows(bands):
    # Check the closed input box used by the second program. The first
    # two rows have the exact identity A=alpha, even before rounding.
    from ast import Assign, Name, literal_eval, parse
    source = (HERE/"four.py").read_text(encoding="utf-8")
    data = {s.targets[0].id: literal_eval(s.value) for s in parse(source).body
            if isinstance(s, Assign) and isinstance(s.targets[0], Name)
            and s.targets[0].id == "ROWS"}["ROWS"]
    _, trace = old["replay"](bands, "sorted")
    need(set(trace) == set(data), "common table rows")
    for word, (alpha, A) in data.items():
        cell = 2-word.count("S"), 3-word.count("R")
        for center, v in [(alpha, old["Cell"](bands[cell]).alpha), (A, trace[word][-1])]:
            need(center-1 < 10**9*v.lo <= 10**9*v.hi < center+1, ("row enclosure", word))
    print("All eighteen input enclosures of the second program hold.")


def main():
    r, bands = tree()
    check_rows(bands)
    for rule in ("beta", "sorted"):
        cost, atoms = layers(bands, rule)
        rate = sum(w for _, w in atoms)
        c = (2*(1-r)/3-cost)/4
        need((rate-r-c).contains(0), "normalization")
        grid = scaled_grid(atoms)
        if rule == "beta":
            inside(rate, "0.8993286780", "0.8993286781", "Beta means")
            inside(fixed(grid, rate, Q("0.17")), "0.90007095", "0.90007096",
                   "Beta means with 17 percent cutoff")
        else:
            inside(rate, "0.8997262650", "0.8997262651", "Sorted means")
            inside(fixed(grid, rate, Q("0.2")), "0.90036900", "0.90036901",
                   "Sorted means with 20 percent cutoff")
            q, t = Q("0.2164"), Q("0.17")
            test = (99*value(atoms, q) + t/price(t))/(100*L(q))
            inside(test, "0.89999234", "0.89999235", "Sorted means at 0.2164 with 17 percent cutoff")
            mean_optimum(atoms, grid, rate)
            random_optimum(r, c, bands[2, 1][1])
    print("All threshold comparisons verified.")


if __name__ == "__main__":
    main()
