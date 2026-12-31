"""A finite-angular, bounded-error continuum shape certificate in 2D.

Reads a proposed unit disk and complex angular data in rational units. Checks
that the proposal is a witness, then bounds every compatible radial shape
under the stated continuation prior. All proof tests are integer comparisons.
"""

import json
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path

from barrier import addscaled, bern, halves, radial
from equator import ONE, PI, STEP, TINY, ZERO, I, P, ration

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")

ROOT = Path(__file__).resolve().parents[1]
ORDER = 24


def root(x):
    return I(isqrt(x.a * P), isqrt(x.b * P) + 1)


def upper(x):
    return F(x.b, P)


def bound(x, y):
    return F(isqrt(x.mag() ** 2 + y.mag() ** 2) + 1, P)


def trig(t):
    assert t.mag() <= 7 * P
    assert 7**201 * 10**150 < factorial(200)
    cs, sn = ONE, t
    c, s = cs, sn
    z = -(t * t)
    for j in range(1, 100):
        cs = (cs * z).scale(1, (2 * j) * (2 * j - 1))
        sn = (sn * z).scale(1, (2 * j) * (2 * j + 1))
        c, s = c + cs, s + sn
    return c + TINY, s + TINY


def times(z, w):
    x, y = z
    u, v = w
    return x * u - y * v, x * v + y * u


def check_trial(size, c):
    assert size == 1 and abs(c[0]) + abs(c[1]) <= F(1, 32)
    # M at b=1/4.  Since |c|<=1/32, distance to center >=7/32.
    z = F(16, 7)
    assert F(15, 7) ** 2 >= F(32, 7)
    assert (
        F(15, 7) + 2 * (sum(z**l / factorial(l) for l in range(1, 20)) + 2 * z**20 / factorial(20))
        < 20
    )


def values(c, samples):
    h = radial(2, STEP, ORDER)
    assert h[0][0].a > P // 2
    error = []
    x, y = map(ration, c)
    n = len(samples)
    for i, pair in enumerate(samples):
        u, v = trig(PI.scale(2 * i, n))
        a, b = trig(x * (ONE - u) - y * v)
        factor = times((-ONE / root(PI), ONE / root(PI)), (a, b))
        prev, poly = ZERO, ONE
        re, im = ZERO, ZERO
        for l, (j, g) in enumerate(h[: ORDER + 1]):
            den = j * j + g * g
            w = (poly * j / den).scale(1 if l == 0 else 2)
            re, im = re + w * j, im - w * g
            prev, poly = poly, (poly * u).scale(2 if l else 1) - prev
        re, im = times(factor, (re, im))
        first = ORDER + 1
        # |h_l(1)|>=|h_0(1)|>1/2 by Nicholson.
        tail = F(8, 2**first * factorial(first))
        error.append(bound(re - ration(pair[0]), im - ration(pair[1])) + tail)
    return max(error)


def modulus(x, y, depth=18):
    # Enclose the real and imaginary Bernstein hulls simultaneously.
    def gap(row):
        return max(0, min(v.a for v in row), min(-v.b for v in row))

    lo = isqrt(gap(x) ** 2 + gap(y) ** 2)
    if lo > P // 4:
        return lo, 1
    assert depth > 0
    a, b = [modulus(u, v, depth - 1) for u, v in zip(halves(x), halves(y))]
    return min(a[0], b[0]), a[1] + b[1]


def crossing():
    h = radial(2, STEP, ORDER)
    b = radial(2, STEP * 15 // 16, ORDER)
    x, y = [ZERO], [ZERO]
    old, z = [ZERO], [ONE]
    u = F(15, 16)
    third = F(1)
    for l in range(ORDER + 1):
        j, g = h[l]
        den = j * j + g * g
        w = 2 if l else 1
        a, r = (g / den).scale(2 * w) / PI, (j / den).scale(2 * w) / PI
        for _ in range(l % 4):
            a, r = -r, a
        x, y = addscaled(x, z, ONE, a), addscaled(y, z, ONE, r)
        old, z = z, addscaled([ZERO] + z, old, I.rational(2 if l else 1), -ONE)
        mag = bound(*b[l])
        p = mag * (1 + l / u) if l else bound(*b[1])
        q = p / u + mag * (1 + l * l / u**2)
        d = q / u + p * (1 + (1 + l * l) / u**2) + mag * 2 * l * l / u**3
        third += d * w * bound(j * j / den, j * g / den)
    l = ORDER + 1
    grad_tail = F(8, 2**l * factorial(l - 1))
    third += 160 * (l + 1) ** 3 * F(8, 15) ** l / factorial(l)
    low, parts = modulus(bern(x), bern(y))
    assert F(low, P) - grad_tail > F(249, 1000)
    assert third < 34
    # u''=-u' at the unit circle, since u vanishes identically there.
    c = F(249, 1000) * (1 - F(1, 32)) - F(34, 6 * 16**2)
    assert c > F(21, 100)
    return F(21, 100), parts


def sqrt_hi(f):
    return F(isqrt(f.numerator * P * P // f.denominator) + 1, P)


def certify(doc, target=F(3, 1000)):
    assert doc["incident"] == [1.0, 0.0] and doc["k"] == 1
    count = doc["receivers"]
    assert type(count) is int and count == len(doc["samples"]) and count in (8, 16, 32)
    assert type(doc["sample_denominator"]) is int and doc["sample_denominator"] > 0
    assert isinstance(doc["error"], (str, int)) and not isinstance(doc["error"], bool)
    assert all(type(v) is int for row in doc["samples"] for v in row)

    proposal = doc["first_eight_trial"]
    assert len(proposal["numerators"]) == 3 and all(type(n) is int for n in proposal["numerators"])
    assert type(proposal["denominator"]) is int and proposal["denominator"] > 0
    size, *c = [F(n, proposal["denominator"]) for n in proposal["numerators"]]
    check_trial(size, c)
    gain, pieces = crossing()
    noise = F(doc["error"])
    assert noise > 0 and target > 0
    obs = [[F(i, doc["sample_denominator"]) for i in pair] for pair in doc["samples"]]
    assert all(len(x) == 2 for x in obs)
    b, u = F(1, 4), F(31, 32)
    H = [bound(*x) for x in radial(2, 31 * STEP // 32, 17)]
    stages = []
    for k in (8, 16, 32):
        if k > count:
            break
        mismatch = values(c, obs[:: count // k])
        tests = []
        for n in range(1, k // 2):
            m = k - n
            alias = 40 * sqrt_hi(
                4
                * upper(PI)
                * (b / 2) ** (2 * m)
                / factorial(m - 1) ** 2
                / (1 - (b / (2 * m)) ** 2)
            )
            amplified = (mismatch + noise + alias) * sqrt_hi(
                upper(PI) / 2 * (H[0] ** 2 + 2 * sum(v * v for v in H[1 : n + 1]))
            )
            l = n + 1
            ratio = b / u + b / (2 * l)
            first = H[l] * upper(PI) * (b / 2) ** l / factorial(l - 1)
            tail = 40 * first * sqrt_hi(F(2) / (1 - ratio**2))
            tests.append(((amplified + tail) / gain, n, alias, amplified, tail))
        radius, cutoff, alias, amplified, tail = min(tests)
        radius = min(radius, F(1, 16))
        scale = 10**8
        err = F(-((-radius.numerator * scale) // radius.denominator), scale)
        stages.append(
            dict(
                receivers=k,
                cutoff=cutoff,
                sample_mismatch=float(mismatch),
                alias=float(alias),
                propagated_low=float(amplified),
                tail=float(tail),
                outer_error=str(err),
                witness=bool(mismatch <= noise),
                certified=bool(err <= target and mismatch <= noise),
            )
        )
    enough = next((stage["receivers"] for stage in stages if stage["certified"]), None)
    reply = (
        "trial not verified against all readings"
        if mismatch > noise
        else "stop"
        if stages[-1]["certified"]
        else "double receiver count"
        if count < 32
        else "accuracy not certified"
    )
    return dict(
        prior=dict(inner_radius="1/4", scattered_trace_norm=20, wall_radii=["31/32", "33/32"]),
        action=reply,
        first_sufficient_stage=enough,
        reference_center=list(map(str, c)),
        reference_radius=str(size),
        reading_error=str(noise),
        target=str(target),
        crossing_gain=str(gain),
        angular_subintervals=pieces,
        steps=stages,
        meaning="Uniform Hausdorff bound for all compatible radial shapes under the prior. Failure of a bound does not imply impossibility.",
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT / "benchmarks/noisy_wave.json")
    parser.add_argument("--target", type=F, default=F(3, 1000))
    args = parser.parse_args()
    doc = json.loads(args.input.read_text())
    print(json.dumps(certify(doc, args.target), indent=2))
