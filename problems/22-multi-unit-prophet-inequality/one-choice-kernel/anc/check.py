"""Check the nine rows and, separately, policies and finite laws.
All numerical comparisons in this file use exact rational arithmetic.
"""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

records = run_path(str(Path(__file__).with_name('mesh_rows.py')))['records']
S = 10**6
LEFT = (1715, 2213, 2481, 2649, 2765, 2851, 2916, 2968, 3010)


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def nodes(n, a, vector, upper):
    """Compare the knots to the implicit partition in the paper."""
    s = (Q(0),) + tuple(Q(i, S) for i in vector)
    require(len(s) == n+1 and s[-1] == 1, 'length or endpoint')
    for x, y in zip(s, s[1:]):
        require(0 <= x < y <= 1, 'order')
        residual = (n-1)*y**n - n*x**(n-1) - Q(a, S)
        require(residual <= 0 if upper else residual >= 0, 'recurrence')
    return s


def covers(n, r, cuts):
    """Test each supporting line b+cq against r(1-(1-q)^n) on [0,1]."""
    if len(cuts) != n or cuts[-1] != 1 or not 0 < r <= 1:
        return False
    m = n-1
    mass, intercept = Q(1), Q(0)
    visits = []
    for p in cuts:
        if not 0 < p <= 1:
            return False
        visits.append((p, mass))
        mass *= 1-p
    slope = sum(w for _, w in visits)
    for p, w in sorted(visits):
        if slope < n*r:
            left = intercept+slope-r
            if left < 0 or left**m * (n*r) < (m*slope/n)**m * slope:
                return False
        intercept += w*p
        slope -= w
    return intercept == 1 and slope == 0


def policy(s):
    """Conditional cutoffs in chronological order, ending with a forced draw."""
    n = len(s)-1
    return [1-Q(n-1, n)*(s[i]**n-s[i-1]**n)/(s[i]**(n-1)-s[i-1]**(n-1))
            for i in range(n, 1, -1)] + [Q(1)]


def atom_law(s):
    """Make the intercept into an ordinary top atom."""
    n = len(s)-1
    increments, sums = [Q(1)], [Q(0), Q(1)]
    for y in s[1:-1]:
        increments.append(increments[-1]*y)
        sums.append(sums[-1]+increments[-1])
    eps = Q(1, 10**10)
    law = [(eps, sums[-2]+increments[-1]/eps)]
    for i in range(n, 0, -1):
        law.append((s[i]-s[i-1]-(eps if i == n else 0), sums[i-1]))
    return law


def ratio(n, law):
    """Use the original optimum and expected maximum for an atomic law."""
    cdf = Q(1)
    prophet = online = Q(0)
    last = None
    for p, x in law:
        require(0 < p <= cdf and x >= 0 and (last is None or last > x), 'law')
        prophet += x*(cdf**n - (cdf-p)**n)
        cdf -= p
        last = x
    require(cdf == 0 and prophet > 0, 'probability or positive mean')
    for _ in range(n):
        online = sum(p*max(x, online) for p, x in law)
    return online/prophet


def check():
    previous, previous_policy = Q(1), Q(1)
    for n, base in enumerate(LEFT, 2):
        (a, xs), (b, ys) = records(n)
        require((a, b) == (100*base, 100*(base+1)), 'printed brackets')
        lower_knots = nodes(n, a, xs, False)
        upper_knots = nodes(n, b, ys, True)
        high, low = Q(S, S+a), Q(S, S+b)
        require((n-1)**2*(previous-high) > Q(1, 100), 'scalar margin')
        lower = Q(S, S+b+1000)
        cuts = policy(upper_knots)
        require(covers(n, lower, cuts), 'coverage')
        upper = ratio(n, atom_law(lower_knots))
        require(low <= upper <= high, 'law outside brackets')
        require((n-1)**2*(previous_policy-upper) > Q(1, 100), 'direct margin')
        require(not covers(n, Q(1), cuts), 'negative control')
        if n == 10:
            require(low < Q(7, 9) and high < Q(7, 9), 'parameter threshold')
        previous, previous_policy = low, lower
        print('n =', n, 'partition, coverage, law and comparison passed')
    print('Verified 9 brackets, 9 policies, 9 atomic laws and 9 successive drops')


if __name__ == '__main__':
    check()
