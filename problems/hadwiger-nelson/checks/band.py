"""Certify a whole band of false radial correlations, using integer arithmetic.

See proportions.md for the three-center cut.  Here series(z, 0) = J0(2 sqrt z)
and series(z, 1) = J1(2 sqrt z)/sqrt z.
"""
import json
from compass import S, check, exact, minus, plus, mul, scale, series, enclosure


def symbol(t):
    t2 = mul(t, t)
    f = series(scale(t2, 1, 4096), 1)  # uniform disk of radius 1/32
    g = series(scale(t2, 1, 4), 0)     # uniform unit circle
    j = series(scale(t2, 1, 100), 0)   # translation by 1/5
    j2 = series(scale(t2, 1, 25), 0)
    h = plus(f, scale(g, 5, 2))
    coef = plus(scale(mul(f, f), 1, 2), scale(mul(h, h), 8))
    s = plus(scale(mul(minus(f, exact(1)), g), 5, 2),
             mul(coef, minus(exact(1), j)))
    s = plus(s, mul(mul(f, f), plus(minus(exact(1), scale(j, 2)), j2)))
    return s, g


def certify():
    n = 4096
    bounds = [symbol(((13*n+5*i)*S//(4*n), -(-(13*n+5*(i+1))*S//(4*n))))
              for i in range(n)]
    b = max(s[1] for s, _ in bounds)
    g = min(y[0] for _, y in bounds)
    check(g >= -S//2 and b <= -6*S//100)
    # The support of the bump is contained in [0,1/1000].
    error = plus(scale(exact(1), 19*32**2, 2*10**6), scale(exact(1), 50, 2000))
    q = plus(scale(error, 1, 2), scale(exact(1), -6, 300))
    check(q[1] <= -S//400)
    return dict(frequency=['13/4', '9/2'], boxes=n, min_J0_lower=enclosure((g,g))[0],
                max_adjusted_symbol_upper=enclosure((b,b))[1],
                noise_coefficient_upper=enclosure(error)[1],
                universal_upper=enclosure(q)[1])


if __name__ == '__main__':
    print(json.dumps(certify(), indent=2))
