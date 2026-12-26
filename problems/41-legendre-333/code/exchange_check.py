"""An actual balanced interchange lift. Check the mask indices and all lags."""

import json
from math import gcd
from pathlib import Path

import check_pair

if not __debug__:
    raise SystemExit("Enable assertions.")

EXAMPLE = Path(__file__).resolve().parents[1] / "evidence" / "exchange-example.json"


def verify():
    a, b = json.loads(EXAMPLE.read_bytes())
    result = check_pair.check([a, b])
    assert result["sums"] == [1, 1] and not result["accepted"]
    lags = result["correlations"]
    assert lags[111] == -2 and lags[7] == 14 and result["failed_lags"][0] == 7
    assert all((v + 2) % 16 == 0 for v in lags[1:])
    assert len(result["failed_lags"]) == 232
    d = [int(x != y) for x, y in zip(a, b)]
    e = [int(a[i] != b[-i]) for i in range(333)]
    assert d != e and d[0] == e[0] == 0
    for k in range(333):
        assert sum(d[j] * e[k-j] for j in range(333)) % 2 == int(k > 0)
    units = [i for i in range(333) if gcd(i, 333) == 1]
    dec = lambda w, u: [w[(j*u) % 333] for j in range(333)]
    assert dec(d, 260) == e
    assert {i for i in units if dec(d, i) == d} == {1, 112, 223, 332, 221, 110}
    assert {i for i in units if dec(d, i) in (d, e)} == {i for i in units if i % 37 in (1, 36)}

    # Work with sets of exponents in the length-37 cyclic ring.
    def product(x, y):
        v = set()
        for i in x:
            for j in y:
                v.symmetric_difference_update({(i+j) % 37})
        return v

    identity = set(range(1, 37))
    omega = {i*i % 37 for i in identity}
    assert product(omega, omega) == omega ^ identity
    generator = {j for j in range(37) if (78797431493 >> j) & 1}

    def power(k):
        v = identity
        for t in bin(k)[2:]:
            v = product(v, v)
            if t == "1":
                v = product(v, generator)
        return v

    q = 262145
    assert power(q) == identity
    assert all(power(q // p) != identity for p in (5, 13, 37, 109))

    def z(h):
        return {0} ^ product(omega ^ identity, power(h)) ^ product(omega, power(q-h))

    def rev(w):
        return {-i % 37 for i in w}

    C = z(1)
    B = z(24771) ^ C ^ rev(C)
    A = identity ^ B ^ rev(B) ^ C ^ rev(C)
    rows = [A, C, rev(C), B, C, rev(C), rev(B), C, rev(C)]
    assert all(d[j] == int(j % 37 in rows[j % 9]) for j in range(333))
    print("Interchange example (1, 24771) passes lag 111, first fails at 7, fails 232 lags.")


if __name__ == "__main__":
    verify()
