"""Independent rational checks. Read only the committed Lean knot declarations."""
from ast import literal_eval
from fractions import Fraction as Q
from pathlib import Path
from re import findall


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def layers(n, p, r):
    """Certify the coverage using Bernstein coefficients on each segment."""
    w, live = [], Q(1)
    for q in p:
        w.append(live)
        live *= 1-q
    require(live == 0, 'last visit')
    require(sum(w) < n, 'factor one must fail at the right derivative at zero')
    nodes = sorted(set([Q(0), *p]))
    pending = list(zip(nodes, nodes[1:]))
    leaves, steps = 0, 0
    while pending:
        a, b = pending.pop()
        steps += 1
        c = sum(v*q for v, q in zip(w, p) if q <= a)
        d = sum(v for v, q in zip(w, p) if q >= b)
        coeffs = [c+d*(a+i*(b-a)/n)-r+r*(1-a)**(n-i)*(1-b)**i
                  for i in range(n+1)]
        if min(coeffs) < 0:
            require(b-a > Q(1, 2**50), 'unresolved coverage')
            pending += [(a, (a+b)/2), ((a+b)/2, b)]
        else:
            leaves += 1
    return leaves, steps


def witness(n, u):
    """Recover a finite upper witness from the values of the envelope at its knots."""
    # Use cumulative products directly for the slope increments.
    from itertools import accumulate
    from operator import mul
    v = [Q(0), *accumulate(accumulate([Q(1), *u[1:-1]], mul))]
    pts = [Q(1, 10**10)]+[1-z for z in reversed(u[:-1])]
    heights = [min(v[i]-(1-p)*v[i-1] for i in range(1, n+1)) for p in pts]
    weights = [b-a for a, b in zip([0]+pts, pts)]
    atoms = [(b-a)/p for a, b, p in zip([0]+heights, heights, weights)]
    require(all(p > 0 for p in weights) and sum(weights) == 1, 'probabilities')
    require(atoms[-1] == 0 and atoms == sorted(atoms, reverse=True), 'monotone quantile')
    require(sum(x*p for x, p in zip(atoms, weights)) == 1, 'mean')
    v = Q(0)
    for _ in range(n):
        v += sum(p*max(0, x-v) for x, p in zip(atoms, weights))
    offline = sum((x-y)*(1-(1-p)**n) for x, y, p in zip(atoms, atoms[1:], pts))
    return v/offline


def run():
    src = Path(__file__).resolve().parents[2]/'monotonicity/lean/Prophet58/MeshData.lean'
    knots = findall(r'xs := (\[.*?\])\) \(ys := (\[.*?\])\)', src.read_text())
    require(len(knots) == 9, 'count')
    links = total = visits = 0
    previous = old = Q(1)
    diffs, independent = [], []
    for n, (a, b) in enumerate(knots, start=2):
        u, w = [[Q(0)]+[Q(i, 10**6) for i in literal_eval(t)] for t in (a, b)]
        require(len(u) == len(w) == n+1 and u[-1] == w[-1] == 1, 'knots')
        # Recover the best parameters allowed by these knots alone.
        def residuals(s):
            return [(n-1)*y**n-n*x**(n-1) for x, y in zip(s, s[1:])]
        left, right = min(residuals(u)), max(residuals(w))
        l = Q(int(left*10**4), 10**4)
        h = Q(-int((-right*10**4)//1), 10**4)
        require(l <= left <= right <= h and h-l == Q(1, 10000), 'brackets')
        links += 2*n
        diffs.append((n-1)**2*(previous-1/(1+l)))
        previous = 1/(1+h)
        cutoffs = [1-Q(n-1, n)*(y**n-x**n)/(y**(n-1)-x**(n-1))
                   for x, y in zip(w[1:], w[2:])]
        lower = 1/(1+h+Q(1, 1000))
        pol = list(reversed(cutoffs))+[Q(1)]
        good, all_steps = layers(n, pol, lower)
        total += good
        visits += all_steps
        upper = witness(n, u)
        require(previous <= upper <= 1/(1+l), 'direct law')
        independent.append((n-1)**2*(old-upper))
        old = lower
    require(min(diffs+independent) > Q(1, 100), 'comparisons')
    require(l > Q(2, 7), 'threshold')
    print('Knot inequalities', links)
    print('Bernstein subintervals', total, 'tested nodes', visits)
    print('Minimum scaled scalar margin', min(diffs), 'at n =', 1+diffs.index(min(diffs)))
    print('Minimum scaled policy-law margin exceeds', int(10**8*min(independent)),
          '/ 100000000 at n =', 1+independent.index(min(independent)))
    test = 1/(1+Q(3414891,10**7))+Q(243548,10**7)-1/(1+l)
    require(test > 0, 'leading term test')
    print('At n = 10, beta + d/n minus v_n exceeds', test)
    value = 0
    ratios = []
    for t in range(1, 4):
        value = sum(max(value, Q(x)) for x in range(3))/3
        maximum = 2-Q(2, 3)**t-Q(1, 3)**t
        ratios.append(value/maximum)
    require(ratios[2] > ratios[1], 'ternary law')
    print('Fixed uniform ternary ratio at n = 2, 3', *ratios[1:])


if __name__ == '__main__':
    run()
