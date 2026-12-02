"""Exact checks for the midpoint four-tap obstruction, independent of tap spacing."""
from itertools import product
from low_degree import graph, verify_word
from filter_blocks import divide, gcd, golay


def norms(real, imag):
    return {e*e + f*f for e, f in product(real, imag)}


def check():
    for prime, possible in [
        (13, norms((1, 2), range(3))),
        (13, norms((1,), range(5))),
        (17, norms(range(4), range(4)) - {0}),
        (17, norms((1, 3), range(3))),
    ]:
        assert all(n % prime for n in possible)
    for prime, root in ((13, 5), (13, 8), (5, 2), (5, 3)):
        for h, ell in product((-1, 1), (-2, -1, 1, 2)):
            w = (1, 2*h % prime, ell*(1-root) % prime, 0, root)
            initial, _, _, _, accepting = graph(w, prime, root)
            assert accepting == {initial}

    w = (1, 0, 0, 3, 3, 0, 0, 0, 3)
    a = (-1,-1,1,1,-1,1,-1,1,-1,-1)
    b = (-1,-1,1,-1,-1,-1,-1,-1,1,1)
    verify_word(tuple(zip(a,b)), w, 5, 3)
    golay(a,b)
    g = gcd(w, w[::-1])
    assert g == (1, 2, 4, 2, 1) and divide(w,g) == ((1,3,0,4,3), ())
    print('Midpoint prime 5 attained by a length-10 Golay word; 32 quartic cases excluded.')


if __name__ == '__main__':
    check()
