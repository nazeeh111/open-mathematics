"""Replay the bounded-area reader against actual five-integer instances."""

from collections import Counter
from pathlib import Path

import marked_lines as ml
import waste_kernel as wk

import transport_assembly as asm


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def windmills(a, copies=1, side="NE", padding=(1, 1)):
    """Tile adjacent squares each around one vacancy, then add full periods."""
    b = a + 1
    P = a * b
    s = a + b
    base = [(0, 0, b, a), (b, 0, a, b), (a, b, b, a), (0, a, a, b)]
    W, H = s * copies, s
    T = [(j * s + x, y, w, h) for j in range(copies) for x, y, w, h in base]
    dx, dy = padding
    T.extend((x, 0, b, a) for x in range(W, W + dx * P, b))
    T.extend((x, a, a, b) for x in range(W, W + dx * P, a))
    T.extend((j * s, y, b, a) for j in range(copies) for y in range(H, H + dy * P, a))
    T.extend(
        (j * s + b, y, a, b) for j in range(copies) for y in range(H, H + dy * P, b)
    )
    T.extend(
        (x, y, a, b) for x in range(W, W + dx * P, a) for y in range(H, H + dy * P, b)
    )
    W, H = W + dx * P, H + dy * P
    T = [
        (x if "E" in side else W - x - w, y if "N" in side else H - y - h, w, h)
        for x, y, w, h in T
    ]
    return (W, H, a, b, len(T)), T


def grids(T):
    return tuple(wk.Grid(x, y, w, h, 1, 1) for x, y, w, h in T)


def audit(X, Z):
    """Check the input instances directly against disjoint grid footprints."""
    W, H, a, b, n = X
    boxes = []
    count = 0
    for x, y, w, h, c, r in Z:
        need = (w, h) in ((a, b), (b, a)) and min(c, r) >= 1
        end = x + c * w
        top = y + r * h
        require(need and 0 <= x < end <= W and 0 <= y < top <= H, X)
        for l, d, t, u in boxes:
            require(
                min(end, t) <= max(x, l) or min(top, u) <= max(y, d), "interior overlap"
            )
        boxes.append((x, y, end, top))
        count += r * c
    require(count == n, "count", n, count)


def rise(X):
    W, H, a, b, n = X
    g = (1 << 4096) + 7
    return H * g + g // 2, W * g + g - 1, b * g, a * g, n


def check(X, G, label, large=False):
    plan = wk.reduce_pallet(*X)
    require(wk.check_grids(plan.core, G), X)
    mode = asm.branch(*X)
    expect = Counter()
    raw = asm.encode(*X, G, stats=expect)
    observed = Counter()
    out = asm.decode(*X, raw, stats=observed)
    require(out is not None and observed == expect, mode)
    audit(X, out)
    if large:
        Y = rise(X)
        # When the two kernel walls differ, both go to the same ordered board.
        require(plan.core.W != plan.core.H)
        lifted = asm.decode(*Y, raw)
        require(lifted is not None)
        audit(Y, lifted)
    print(
        label,
        mode,
        X,
        plan.core,
        "bytes",
        len(raw),
        "grids",
        len(out),
        "scaled",
        large,
        flush=True,
    )
    print(dict(expect), flush=True)
    return raw, observed


def run():
    W, H, a, b, n = 17, 11, 2, 3, 31
    z = (W, H, a, b, n)
    word = "4082008200084200802008401080100800"
    G = ml.decode(*z, bytes.fromhex(word))
    check(z, G, "one vacancy", True)
    z = (20101, 20302, 100, 101, 40405)
    word = "3c6521e0200080080100800014000001408000180000200107e0002000002000"
    G = ml.decode(*z, bytes.fromhex(word))
    raw, _ = check(z, G, "two vacancies", True)
    t = 1 << 4096
    huge = (2 * t * t + t + 1, 2 * t * t + 3 * t + 2, t, t + 1, 4 * t * t + 4 * t + 5)
    require(wk.reduce_pallet(*huge).core == wk.reduce_pallet(*z).core)
    lifted = asm.decode(*huge, raw)
    require(lifted is not None)
    audit(huge, lifted)
    print(
        "Same word on coprime tiles",
        tuple(v.bit_length() for v in huge),
        "input bits",
        len(lifted),
        "lifted grids",
    )
    z, T = windmills(8, 4, "SW")
    raw, stats = check(z, grids(T), "interior cuts", True)
    path = Path(__file__).with_name("assembly-140.hex")
    saved = bytes.fromhex(path.read_text("ascii"))
    require(raw == saved, "regenerated word differs")
    out = asm.decode(*z, saved)
    require(out)
    reconstructed = {
        (x + i * w, y + j * h, w, h)
        for x, y, w, h, c, r in out
        for i in range(c)
        for j in range(r)
    }
    require(reconstructed != set(T), "completion should change")
    print("Physical replacements", len(set(T) - reconstructed))
    require(stats["additional columns"] > 0 and stats["logical cells"] > 0)
    print("PASS")


if __name__ == "__main__":
    run()
