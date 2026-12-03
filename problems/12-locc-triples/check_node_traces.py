"""Decide the two regular node eigenlines by rational trace signs."""
from fractions import Fraction as Q
from itertools import combinations
from check_directional import discriminator, rotation
from balanced_inputs import encodings
from check_imprimitive_graph import identity, multiply, subtract, transpose


def plus(a, b, factor=1):
    return [[x + factor*y for x, y in zip(row, other)] for row, other in zip(a, b)]


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def node(t, s, sign):
    eye = identity(6)
    c = trace(t)/2
    assert abs(c) < 1
    q = plus(plus(multiply(t, t), t, -2*c), eye)
    num = multiply(plus(eye, t, sign), q)
    p = [[x/(4*(1-sign*c)) for x in row] for row in num]
    assert multiply(p, p) == p and trace(p) == 2
    d = multiply(multiply(p, transpose(s)), p)
    u = trace(d)
    v = (u*u - trace(multiply(d, d)))/2
    disc = u*u - 4*v
    assert disc != 0
    if disc < 0:
        return 0, 0
    assert 1-u+v != 0 and 1+u+v != 0
    b = subtract(s, transpose(s))
    st = multiply(s, transpose(t))
    k = multiply(transpose(b), subtract(st, transpose(st)))
    # q(z) = sign * tr(K (D-zP)(D-zP)^T) reduced modulo z^2-u z+v.
    dd = multiply(d, transpose(d))
    linear = -sign * trace(multiply(k, plus(plus(d, transpose(d)), p, -u)))
    const = sign * trace(multiply(k, plus(dd, p, -v)))
    total = linear*u + 2*const
    prod = linear*linear*v + linear*const*u + const*const
    if prod < 0:
        return 2, 1
    if prod == 0:
        return 2, 1 + int(total <= 0)
    return 2, 2 * int(total < 0)


def census(rotations):
    rows = []
    for i, j in combinations(range(3), 2):
        k = 3-i-j
        t = multiply(transpose(rotations[i]), rotations[j])
        s = multiply(transpose(rotations[i]), rotations[k])
        for sign in (-1, 1):
            rows.append((i, j, sign, node(t, s, sign), node(transpose(t), transpose(s), sign)))
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    gates = encodings((2, 3, 4, 1, 2, 3, Q(-3, 2), 2, -3))
    assert discriminator(gates) < 0
    rotations = [rotation(g) for g in gates]
    t, s = [multiply(transpose(rotations[0]), r) for r in rotations[1:]]
    h = multiply(transpose(t), s)
    assert [trace(r)/2 for r in (t,s,h)] == [
        Q(-373273,497025), Q(-219373537,2505503025), Q(21385181199,24598471921)]
    b = subtract(s, transpose(s))
    c = trace(t)/2
    eye = identity(6)
    quadratic = plus(plus(multiply(t,t), t, -2*c), eye)
    for sign, expected in ((1, Q(-165636768396902400,4150682023733241953)),
                           (-1, Q(-505984198964480000,1918169874977728909))):
        num = multiply(plus(eye,t,sign), quadratic)
        p = [[x/(4*(1-sign*c)) for x in row] for row in num]
        comp = multiply(multiply(p,b),p)
        assert trace(multiply(comp,comp)) == expected
    rows = census(rotations)
    assert rows[1] == (0, 1, 1, (2, 1), (2, 1))
    print("Verified the three simple relative spectra and both nonzero skew compressions.")
    for i, j, sign, forward, reverse in rows:
        print(f"Pair {i}{j}, sign {sign:+}: (real lines, successful lines) "
              f"{forward} forward, {reverse} reverse.")
