"""Run one elongated family and check its decoded original-coordinate grids."""

from collections import Counter
from pathlib import Path

import waste_kernel as wk

import elongated as el


def require(test, *detail):
    if not test:
        raise ArithmeticError(detail)


def long_side(b, m=None):
    """An area optimum, with unbounded kernel area relative to K(ab)^2."""
    if m is None:
        m = b * b
    a = b - 1
    P = a * b
    H = P + a + b
    W = m * P + 1
    q = (m - 1) * P + b
    X = wk.Instance(W, H, a, b, m * H + 1)
    G = (
        (0, 0, b, a, 1, b),
        (b, 0, a, b, b, a),
        (P + b, 0, b, a, (m - 2) * a, b),
        (q, 0, a, b, (W - q) // a, a),
        (0, P, a, b, m * b, 1),
        (0, P + b, b, a, m * a, 1),
    )
    require(X.waste == a + b and X.waste < P and wk.check_grids(X, G))
    return X, G


def audit(X, grids):
    W, H, a, b, n = X
    count = 0
    boxes = []
    for x, y, w, h, c, r in grids:
        need = (w, h) in ((a, b), (b, a)) and c > 0 and r > 0
        end, top = x + w * c, y + h * r
        require(need and 0 <= x < end <= W and 0 <= y < top <= H)
        require(all(end <= l or x >= e or top <= d or y >= t for l, d, e, t in boxes))
        count += c * r
        boxes.append((x, y, end, top))
    require(count == n)


def run_long(b):
    X, G = long_side(b)
    require(wk.reduce_pallet(*X).core == X)
    stats = Counter()
    word = el.encode(*X, G, stats=stats)
    out = el.decode(*X, word)
    require(out)
    audit(X, out)
    require(not el.verify(*X[:4], X.n + 1, word))
    print("elongated", X, len(out), "grids", dict(stats), flush=True)
    return word


def kernel():
    """The two-vacancy construction from the waste kernel, Section 8."""
    first = (
        (0, 0, 6, 5, 6, 5),
        (0, 25, 5, 6, 4, 7),
        (20, 30, 5, 6, 1, 2),
        (25, 36, 5, 6, 1, 1),
    )
    second = tuple(
        (56 - x - w * c, 67 - y - h * r, w, h, c, r) for x, y, w, h, c, r in first
    )
    return (
        first + second + tuple((20 + 5 * i, 25 + 6 * i, 6, 5, 1, 1) for i in range(3))
    )


def example(t):
    return wk.Instance(
        2 * t * t + t + 1, 2 * t * t + 3 * t + 2, t, t + 1, 4 * t * t + 4 * t + 5
    )


def saved(n):
    return bytes.fromhex(
        Path(__file__).with_name(f"elongated-{n}.hex").read_text("ascii")
    )


def replay():
    raw = saved(327)
    for t in (100, 1 << 4096):
        X = example(t)
        plan = wk.reduce_pallet(*X)
        require(plan.core == wk.Instance(56, 67, 5, 6, 125))
        stats = Counter()
        require(el.encode(*X, kernel(), stats) == raw)
        out = el.decode(*X, raw)
        require(out and stats["data bits"] == 327)
        audit(X, out)
        require(not el.verify(*X[:4], X.n + 1, raw))
        print(
            "same 327 bits, input lengths",
            tuple(x.bit_length() for x in X),
            "grids",
            len(out),
            "single transfers",
            stats["single transfers"],
            flush=True,
        )

    for b in (3, 4, 5, 8, 11):
        word = run_long(b)
        if b == 5:
            require(word == saved(452))

    # An arbitrarily long input whose reduction removes full periods.
    import marked_lines as ml

    T = 1 << 4096
    X = wk.Instance(17 + 6 * T, 11, 2, 3, 31 + 11 * T)
    G = ml.decode(17, 11, 2, 3, 31, bytes.fromhex("4082008200084200802008401080100800"))
    G = G + ((17, 0, 3, 2, 114, 4), (17, 8, 2, 3, 171, 1))
    stats = Counter()
    data = el.encode(*X, G, stats)
    answer = el.decode(*X, data)
    require(answer)
    audit(X, answer)
    print(
        "period lift",
        stats["data bits"],
        "data bits",
        len(answer),
        "grids",
        X.n.bit_length(),
        "bits in the tile count",
    )
    print("PASS")


if __name__ == "__main__":
    replay()
