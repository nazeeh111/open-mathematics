"""All-angle certification for a single incident wave.

The inputs are integer Fourier coefficients of real squared radii and
outgoing trial traces. Neither their generation nor any solver is trusted.
Python 3.10+ with assertions. See paper/menu-certificate.tex.
"""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path

from equator import PI, STEP, I, P, starts, up

if not __debug__:
    raise RuntimeError("assertions are required")

S = 10**30
J = 8
ARC = 8192
ROOT = Path(__file__).resolve().parent
DATA = ROOT / "receivers-input.json"


def ceilmag(u, v):
    return isqrt(u * u + v * v) + 1 if u or v else 0


def plus(a, b):
    return (a[0] + b[0], a[1] + b[1])


def minus(a, b):
    return (a[0] - b[0], a[1] - b[1])


def times(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def per(a, w):
    return a[0] * w, a[1] * w


def rot(a, i):
    x, y = a
    return ((x, y), (-y, x), (-x, -y), (y, -x))[i % 4]


def root_ival(a):
    assert a.a > 0
    return I(isqrt(a.a * P), isqrt(a.b * P) + 1)


def center(a):
    b = ((a.a + a.b) * S + P) // (2 * P)
    assert (b - 1) * P <= S * a.a <= S * a.b <= (b + 1) * P
    return b


def quant(v):
    return center(v[0]), center(v[1])


def constants(k, N, mult):
    # Y grows rapidly at these high orders. Retain the full interval
    # precision until converting the *normalized* coefficients.
    hank = list(starts(k * STEP)[0])
    for l in range(1, N + 1):
        hank.append(tuple(y.scale(2 * l, k) - x for x, y in zip(hank[-2], hank[-1], strict=True)))
    prev, final = hank[N - 1], hank[N]
    assert N >= 2 * k
    assert sum(t.mag() ** 2 for t in prev) < sum(t.lower() ** 2 for t in final)
    factor = I.rational(mult) / root_ival(PI.scale(k))
    rows, reference = [], []
    for l in range(N + 1):
        h, y = hank[l]
        h = I(max(-P, h.a), min(P, h.b))  # plane-wave Fourier coefficient
        den = h * h + y * y
        inverse = (h / den, -y / den)
        d = rot(per(inverse, I.rational(-2) / PI), l + 1)
        re, im = times(hank[l + 1], (h, -y))
        b = minus((I.rational(l), I.rational(0)), per((re / den, im / den), I.rational(k)))
        far = rot(times((factor, -factor), inverse), -l)
        rows.append((d, b, far))
        reference.append(quant(rot(per(far, -h), l)))
    assert sum(u.mag() for u in rows[-1][0]) * 10**23 < P
    return rows, reference


def geometry(obj):
    m = obj["m"]
    D = obj["wall_scale"]
    H0 = H1 = H2 = 0
    energies = []
    walls = obj["walls"]
    for z in walls:
        assert len(z) == 2 * m + 1 and z[m] == [0, 0] and z[m + 1] == [0, 0]
        assert all(type(x) is int and type(y) is int for x, y in z)
        assert all(z[m - j] == [z[m + j][0], -z[m + j][1]] for j in range(m + 1))
        a = [ceilmag(x, y) for x, y in z]
        H0 = max(H0, sum(a))
        H1 = max(H1, sum(v * abs(i - m) for i, v in enumerate(a)))
        H2 = max(H2, sum(v * (i - m) ** 2 for i, v in enumerate(a)))
        energies.append(sum(x * x + y * y for x, y in z))
    assert 1000 * H0 < D and 10 * H1 < D and H2 + 2 * H0 < D
    intervals = sorted((2 * u * D * D - 4 * u * u, 2 * u * D * D) for u in energies)
    assert all(a[1] < b[0] for a, b in zip(intervals, intervals[1:]))
    diffs = [
        sum((a - c) ** 2 + (b - d) ** 2 for (a, b), (c, d) in zip(x, y, strict=True))
        for i, x in enumerate(walls)
        for y in walls[:i]
    ]
    dist = (97 * isqrt(min(diffs)) * 10**10) // (100 * D)
    assert dist > 0
    return [H0, H1, H2], dist


def pack(row, w):
    # Signed coefficient evaluation at a positive power of 256.
    pos = int.from_bytes(b"".join(max(v, 0).to_bytes(w, "little") for v in row), "little")
    neg = int.from_bytes(b"".join(max(-v, 0).to_bytes(w, "little") for v in row), "little")
    return pos - neg


def unpack(p, w, n):
    half = 1 << (8 * w - 1)
    offset = int.from_bytes(half.to_bytes(w, "little") * n, "little")
    b = (p + offset).to_bytes(w * n, "little")
    return [int.from_bytes(b[i : i + w], "little") - half for i in range(0, w * n, w)]


def conv(a, b):
    # The base is so wide that each exact complex convolution coefficient
    # is strictly inside its signed digit. No carries after adding the bias.
    n = len(a) + len(b) - 1
    x, y = zip(*a, strict=True)
    u, v = zip(*b, strict=True)
    bound = 2 * min(len(a), len(b)) * max(map(abs, x + y)) * max(map(abs, u + v))
    w = max(1, (bound.bit_length() + 8) // 8)
    assert bound < 1 << (8 * w - 1)
    real, imag = times((pack(x, w), pack(y, w)), (pack(u, w), pack(v, w)))
    return zip(unpack(real, w, n), unpack(imag, w, n), strict=True)


def coefficients(n, k, first, second):
    # Arrays contain S * j! times the j-th Taylor coefficient before
    # the single final flooring at each order.
    a = [first, second]
    for j in range(J - 1):
        v = plus(per(a[j + 1], -2 * (2 * j + 1)), per(a[j], n * n - 4 * j * j - k * k))
        if j:
            v = minus(v, per(a[j - 1], 2 * k * k * j))
        a.append(v)
    return [(x // factorial(i), y // factorial(i)) for i, (x, y) in enumerate(a)]


def trial(obj, idx, table, maxz):
    k, N, m = obj["k"], obj["N"], obj["m"]
    L = obj["normalization"]
    D = obj["trace_scale"]
    W = obj["wall_scale"]
    trace = obj["traces"][idx]
    wall = obj["walls"][idx]
    assert len(trace) == 2 * N + 1 and S % D == 0
    series = []
    far = []
    size = 0
    moment = 0
    for j, (x, y) in enumerate(trace):
        assert type(x) is int and type(y) is int
        n = abs(j - N)
        first = (x * (S // D), y * (S // D))
        d, b, h = table[n]
        v = (I.rational(x, D), I.rational(y, D))
        second = quant(plus(d, times(b, v)))
        size += ceilmag(*first) + up(ceilmag(*second) + 2, k + n + 2)
        series.append(coefficients(n, k, first, second))
        a = quant(times(h, v))
        far.append(a)
        moment += n * n * (ceilmag(*a) + 2)
    # Cauchy on |z|=1/128. The rounding of second changes the
    # derivative by at most two ticks per mode.
    E = 3 ** up(k + N + 2, 64)
    q = F(128 * maxz, W)
    assert 0 < q < 1
    tail = F(E * size, S) * q ** (J + 1) / (1 - q)
    init = F(2 * (2 * N + 1) * E, S)
    omitted = F(1000, 10**23)
    parts = list(zip(*series, strict=True))
    out = list(parts[-1])
    for level in range(J - 1, -1, -1):
        out = [(x // W, y // W) for x, y in conv(out, wall)]
        off = (J - level) * m
        for i, z in enumerate(parts[level]):
            out[i + off] = plus(out[i + off], z)
    residual = F(sum(ceilmag(*v) for v in out) + 10 * len(out), S)
    normalized = 130 * L * (residual + tail + init + omitted)
    assert sum(ceilmag(*a) + 2 for a in far) <= 100 * S
    bend = F(moment, S) * F(2 * 22, 7 * ARC) ** 2 / 8
    return far, normalized, bend


def floor_scaled(z):
    return z[0] // S, z[1] // S


@lru_cache(None)
def roots():
    # One step from Taylor series, then propagate 8192 signed rotations.
    p = PI.scale(2, ARC)
    x = center(p)
    assert 0 < x < S // 1000
    w = x * x
    c, s = S, x
    f, g = S, x
    for i in range(1, 7):
        f = f * w // (S * S * (2 * i) * (2 * i - 1))
        g = g * w // (S * S * (2 * i) * (2 * i + 1))
        c += (-1) ** i * f
        s += (-1) ** i * g
    a = [(S, 0)]
    for _ in range(ARC - 1):
        a.append(floor_scaled(times(a[-1], (c, s))))
    # Independent of the input profiles.
    err = F(2, S)
    for _ in range(13):
        err = 3 * err + F(101, 10**21) + F(2, S)
    assert err < F(1, 10**11)
    return a


def samples(far):
    # Cooley-Tukey with positive sign. Negative modes wrap in the usual way.
    data = [(0, 0)] * ARC
    N = len(far) // 2
    for j, a in enumerate(far):
        t = (j - N) % ARC
        rev = int(format(t, "013b")[::-1], 2)
        data[rev] = a
    unit = roots()
    for k in range(13):
        half = 1 << k
        for l in range(half):
            phase = unit[l * (ARC // (2 * half))]
            for i in range(l, ARC, 2 * half):
                y = floor_scaled(times(data[i + half], phase))
                x = data[i]
                data[i] = plus(x, y)
                data[i + half] = minus(x, y)
    return data


def length2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


def split_cells(grid):
    # A rectangle gives a common-response disk. Test the larger of
    # the two endpoint radii, then use linear interpolation in the proof.
    def diameter(points):
        re, im = zip(*points, strict=True)
        return (max(re) - min(re)) ** 2 + (max(im) - min(im)) ** 2

    n = len(grid)
    columns = list(zip(*grid, strict=True))
    maxgap = 0
    groups = []
    for j, c in enumerate(columns):
        b = columns[(j + 1) % ARC]
        split = max(range(1, n), key=lambda i: length2(c[i], c[i - 1]))
        val = max(diameter(row) for row in (b[:split], c[:split], b[split:], c[split:]))
        groups.append(split)
        maxgap = max(maxgap, val)
    return F(isqrt(maxgap) + 1, 2 * S), groups


def round_up(x, scale=10**8):
    return up(x.numerator * scale, x.denominator)


def make_plan(obj, grid, reference, pe):
    """Designated scalar projection and two valid common readings at each split."""
    unit = 10**7
    assert pe + F(1, 10**6) < F(2, 100)
    radius = round_up(pe + F(1, 10**6), unit)
    n = len(grid)
    phase = roots()
    N = len(reference) - 1
    assert sum(ceilmag(*v) + 2 for v in reference) * 2 < 10**8 * S
    tick = lambda z: [a * unit // S for a in z]
    rows = []
    margins = []
    for j, h in enumerate(obj["targets"], 1):
        point = (0, 0)
        for l in range(-N, N + 1):
            point = plus(point, floor_scaled(times(reference[abs(l)], phase[(l * h * 2) % ARC])))
        Y = [tick(signal[h * 2]) for signal in grid]
        replies = []
        for group in (Y[:j], Y[j:]):
            reply = [(min(values) + max(values)) // 2 for values in zip(*group, strict=True)]
            safe = unit // 4 - radius
            assert safe > 0 and all(length2(reply, y) < safe * safe for y in group)
            replies.append(reply)
        # Dot product test with no normalization in the stored coefficients.
        sep = minus(Y[j], Y[j - 1])

        def scalar(z, sep=sep):
            return z[0] * sep[0] + z[1] * sep[1]

        left = max(map(scalar, Y[:j]))
        right = min(map(scalar, Y[j:]))
        magnitude = ceilmag(*sep)
        assert magnitude > 0
        margins.append((right - left) // magnitude - 2 * radius)
        rows.append(
            dict(
                split=j,
                slot=h,
                reference=tick(point),
                predictions=Y,
                normal=sep,
                twice_threshold=left + right,
                common=replies,
            )
        )
    return dict(
        candidates=n,
        wavenumber=obj["k"],
        scale=obj["normalization"],
        unit=unit,
        radius=radius,
        min_projected_gap=min(margins),
        angles_per_turn=obj["resolution"],
        tests=rows,
    )


def run(obj, verbose=False, plan_file=None, save=False):
    k, N, m, L, loc = (obj[key] for key in ("k", "N", "m", "normalization", "targets"))
    n = len(obj["walls"])
    assert n in (16, 32, 64) and len(obj["traces"]) == n and len(loc) == n - 1
    assert all(
        type(i) is int
        for i in (k, N, m, L, obj["wall_scale"], obj["trace_scale"], obj["resolution"], *loc)
    )
    assert 8 <= k <= 128 and k * 2 <= N <= 600 and 1 <= m <= 250 and 0 < L <= 10**7
    assert obj["wall_scale"] == 10**16 and obj["trace_scale"] > 0
    assert obj["resolution"] == 4096 and all(0 <= j < 4096 for j in loc)
    M, dist = geometry(obj)
    tab, reference = constants(k, N, L)
    if verbose:
        print("geometry", M, dist, flush=True)
    pe = F()
    ae = F()
    grid = []
    for i in range(n):
        v, e, b = trial(obj, i, tab, M[0])
        pe = max(pe, e)
        ae = max(ae, b)
        grid.append(samples(v))
        if verbose and i % 4 == 3:
            print(i + 1, "of", n, "bounds", float(pe), float(ae), flush=True)
    arc, groups = split_cells(grid)
    gap2 = min(
        length2(grid[i][2 * h], grid[j][2 * h])
        for m0, h in enumerate(loc)
        for i in range(m0 + 1)
        for j in range(m0 + 1, n)
    )
    gap = F(isqrt(gap2), S) - 2 * (pe + F(1, 10**11))
    error = pe + ae + F(1, 10**11)
    if verbose:
        print("cluster", float(arc), "cross", float(gap), "debit", float(error), flush=True)
    plan = make_plan(obj, grid, reference, pe)
    if verbose:
        print("projection margin", plan["min_projected_gap"], flush=True)
    assert arc + error < F(1, 4) and gap > F(4, 5)
    assert plan["min_projected_gap"] * 5 > 4 * plan["unit"]
    if plan_file:
        if save:
            plan_file.write_text(json.dumps(plan, separators=(",", ":")) + "\n")
        else:
            assert json.loads(plan_file.read_text()) == json.loads(json.dumps(plan))

    # Exercise the independent fixed/adaptive decision tree on all indices.
    for target in range(n):
        lo, hi = 0, n
        for _ in range(n.bit_length() - 1):
            mid = (lo + hi) // 2
            slot = 2 * loc[mid - 1]
            answer = grid[target][slot]
            matching = [j for j in range(lo, hi) if length2(answer, grid[j][slot]) * 64 < 9 * S * S]
            if max(matching) < mid:
                hi = mid
            elif min(matching) >= mid:
                lo = mid
            else:
                raise AssertionError("opposite predictions share an answer")
        assert lo == target == hi - 1
    return dict(
        candidates=n,
        wavenumber=k,
        mode_limit=N,
        angle_cells=ARC,
        fixed_minimum=n - 1,
        adaptive_minimum=n.bit_length() - 1,
        noise_interval=[str(F(1, 4 * L)), str(F(2, 5 * L))],
        minimum_projection_gap_units_1e7=plan["min_projected_gap"],
        listed_prediction_error_units_1e7=plan["radius"],
        hausdorff_lower_units_1e10=dist,
        geometry_units_1e16=M,
        scale=L,
        bounds_units_1e8=dict(
            nonlinear_error=round_up(pe),
            angular_interpolation=round_up(ae),
            total=round_up(error),
            per_side_radius=round_up(arc + error),
            minimum_cross_gap=gap * 10**8 // 1,
        ),
        distinct_splits=len(set(groups)),
        centers=loc,
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--details", action="store_true")
    parser.add_argument("--plan", type=Path)
    parser.add_argument("--write-plan", action="store_true")
    parser.add_argument("table", type=Path, nargs="?", default=DATA)
    args = parser.parse_args()
    if args.write_plan and args.plan is None:
        parser.error("supply the output path with --plan")
    if args.table == DATA and args.plan is None:
        args.plan = ROOT / "receiver-plan.json"
    table = json.loads(args.table.read_text())
    print(json.dumps(run(table, args.details, args.plan, args.write_plan), indent=2))
