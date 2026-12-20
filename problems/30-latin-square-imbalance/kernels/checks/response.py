"""Exact rational checks of the two frequencies, including cell coincidences."""
from fractions import Fraction as Q
from itertools import product


def J(t):
    return (t % 1) * (1 - t % 1)


def tau(t):
    return 2*min(t % 1, -t % 1)


def h(t):
    return t*(6+t*(-9+4*t))


def H(t):
    return t*t*(3+t*(-3+t))


def response(l, y):
    return l*((l*y) % 1-Q(1, 2))


def primitive(l, y, eta):
    # Integral from zero. The regularized response uses the two one-sided
    # corrections over each cell. Endpoints of the cells have integral zero.
    r = (l*y) % 1
    z = -r*(1-r)/2
    d = min(r, 1-r)
    if eta and d < l*eta:
        return z + (d-l*eta*H(d/(l*eta)))/2
    return z


def value(l, y, eta):
    r = (l*y) % 1
    if not eta:
        return response(l, y)
    d = min(r, 1-r)
    t = min(1, d/(l*eta))
    return l*(1 if r < Q(1, 2) else -1)*(d-Q(h(t), 2))


def integrated(l, delta, eta):
    # Split at every change of orientation and of polynomial. Integrate each
    # cubic by the three open nodes of Milne's rule.
    y = {Q(0), Q(1), delta/2 % 1, (-delta/2) % 1, ((1-delta)/2) % 1}
    for i, side, sign, shift in product(range(l+1), [-1, 0, 1],
                                        [-1, 1], [0, delta]):
        x = sign*(Q(i, l)+side*eta)/2-shift
        y.add(x % 1)
    y = sorted(y)
    out = 0
    for a, b in zip(y, y[1:]):
        for j, wt in [(1, 2), (2, -1), (3, 2)]:
            t = a+(b-a)*j/4
            x, z = tau(t), tau(t+delta)
            out += (b-a)*wt*((x > z)-(x < z))*(value(l, x, eta)-value(l, z, eta))/3
    return out


def test_integrals():
    assert (h(0), h(1), H(0), H(1)) == (0, 1, 0, 1)
    cases = 0
    for l, eta, denominator in product((1, 2), (0, Q(1, 12), Q(3, 14)), (12, 21, 31)):
        for j in range(denominator):
            d = Q(j, denominator)
            actual = integrated(l, d, eta)
            assert actual == -4*primitive(l, d, eta), (l, d, eta, actual, -4*primitive(l, d, eta))
            if not eta or min((l*d) % 1, (-l*d) % 1) >= l*eta or not ((l*d) % 1):
                assert actual == 2*J(l*d)
            cases += 1
    return cases


def transport():
    # Two four-cycles giving opposite compensations, no random input.
    primes = (29, 29, 31, 31)
    pi = [(1, 3, 4, 2), (1, 2, 4, 3)]
    weights = [[30-primes[p.index(-2*t % 5)] for t in p] for p in pi]
    assert all(sum(a) == 0 for a in weights + list(zip(*weights)))
    cases = 0
    for a, d, j in product(range(2), range(5), range(3)):
        t = [Q(d*v, 5)+Q(j, 3) for v in pi[a]]
        common = 30*sum(map(J, t))
        observed = sum(b*J(y)+w*J(2*y) for b, w, y in zip(primes, weights[a], t))
        assert observed == common
        cases += 1
    # The smallest grid here has enough width to make the inverse warp
    # monotone. On [0,1], h' lies between -3/4 and 6.
    eta = Q(23, 100)
    assert max(abs(4-i/eta) for i in [Q(-3, 4), 6]) < min(primes)
    return cases


if __name__ == '__main__':
    print('Exact sign integrals', test_integrals(), 'weight identities', transport())
