"""A positive control for both global cubic equations, using b=1+X+Z."""
from math import isqrt, prod


def check_prime(p):
    if p < 10**12:
        assert p >= 2 and all(p % t for t in range(2, isqrt(p) + 1))
        return
    # 7 has order p-1. This also proves p prime.
    factors = [2]*5 + [3]*2 + [5, 37, 211, 2333, 174532471741]
    assert prod(factors) == p - 1 and pow(7, p - 1, p) == 1
    for q in set(factors):
        check_prime(q)
        assert pow(7, (p - 1)//q, p) != 1


def norm(f):
    # Bareiss determinant of multiplication by f(z) on the power basis of L.
    f = f + [0]*(37 - len(f))
    a = [[f[(i-j) % 37] - f[36-j] for j in range(36)] for i in range(36)]
    d = 1
    for k in range(35):
        assert a[k][k]
        for i in range(k + 1, 36):
            for j in range(k + 1, 36):
                v = a[k][k]*a[i][j] - a[i][k]*a[k][j]
                a[i][j], rem = divmod(v, d)
                assert rem == 0
        d = a[k][k]
    return a[-1][-1]


def contributions(p, z, w, row, y=False):
    # Each prime of E is specified by the reductions (z,w).
    assert p % 111 == 1 and 1 < z < p and 1 < w < p
    assert pow(z, 37, p) == pow(w, 3, p) == 1
    assert (z + 2 if y else (1 + z)**3 + w) % p == 0
    # Z0 selects one root w. U, Y, phi Y select both roots.
    roots = (w,) if row == 'v' else (w, w*w % p)
    # phi Y occurs to power 2, Y to power -2. 3^(-1) = 25 mod 37.
    terms = [(25, 2), (1, -2)] if y else [(1, 1)]
    result = [0]*18
    for root in roots:
        for k, weight in terms:
            # Delta F = h(F)/F, and 10^(-1) = 26 mod 37.
            for shift, sign in [(26, 1), (1, -1)]:
                for i in range(1, 19):
                    x = pow(z, i*shift*k, p)
                    t = (x + pow(x, -1, p) if row == 'v' else
                         root**2*(1 - root*x)*pow(1 - root**2*x, -1, p))
                    symbol = pow(t, (p-1)//3, p)
                    index = (1, root, root*root % p).index(symbol)
                    result[i-1] += index*weight*sign
    return [n % 3 for n in result]


def check():
    # For b=1+X+Z, Z0=(1+z)^3+w, P=1+z+z^2, Y=2+z.
    u = [(51283, 19931, 33916), (727273, 340071, 670441),
         (4577597987120172966241, 4073727773732444042153, 1544105117860993652997)]
    y = [(1777, 1775, 1147), (25781083, 25781081, 5157975)]
    for p, _, _ in u + y:
        check_prime(p)
    assert norm([1, 3, 12, 19, 15, 6, 1]) == prod(p for p, _, _ in u)
    assert norm([1, 1, 1]) == 1
    assert norm([2, 1]) == prod(p for p, _, _ in y)
    for row in ('v', 'u'):
        vectors = [contributions(*prime, row) for prime in u]
        if row == 'u':
            vectors += [contributions(*prime, row, y=True) for prime in y]
        sums = [sum(col) % 3 for col in zip(*vectors)]
        assert not any(sums) and any(any(x) for x in vectors)
        print(row, 'contributions by rational prime', *(''.join(map(str, x)) for x in vectors))
        print(row, 'basis sums', sums)
    assert pow(167, 18, 37) == 36 and pow(167, 18, 9) == 1
    assert pow(3, 9, 37) == 36 and pow(3, 12, 37) == 10
    assert pow(3, 18, 37)==1 and 54%37


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
