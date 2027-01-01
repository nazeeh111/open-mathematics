"""Cross-check the jumped construction against Lean's finite reference search.

Build LeastLift and its dependencies first. Run this script in the problem
directory. The comparison includes signed mixed terms, the five-test gate,
unique(F), and the actual grids lifted from four corner placements.
"""

import itertools
import subprocess
from collections import Counter
from pathlib import Path

import least_waste as lw
import waste_kernel as wk


def physical(z, grids):
    """Small independent expansion for the four-corner witnesses only."""
    rects = []
    for x, y, w, h, cols, rows in grids:
        assert (w, h) in [(z.a, z.b), (z.b, z.a)]
        for i, j in itertools.product(range(cols), range(rows)):
            left, r = x + i * w, x + (i + 1) * w
            b, t = y + j * h, y + (j + 1) * h
            assert 0 <= left < r <= z.W and 0 <= b < t <= z.H
            for lo, hi, bot, top in rects:
                assert r <= lo or hi <= left or t <= bot or top <= b
            rects.append((left, r, b, t))
    assert len(rects) == z.n


def cases():
    for a, b in itertools.combinations_with_replacement(range(1, 6), 2):
        for W, H in itertools.product(range(b, 10), repeat=2):
            # Include rounded walls, both label orders and signed deficits.
            scale = 1 + (W + H) % 3
            u, v = a * scale, b * scale
            if H % 2:
                u, v = v, u
            A, B = W * scale + scale - 1, H * scale
            n = max(1, W * H // (a * b) + (W - H) % 3 - 1)
            F = 1 << ((W + H) % 4)
            r = lw.reduce(A, B, u, v, n)
            assert r is not None
            yield (
                (0, A, B, u, v, n, F),
                r.center[:4]
                + r.left[:4]
                + r.right[:4]
                + r.coefficients
                + (int(not r.excluded),)
                + r.unique(F)[:4],
            )
    # The support direction can have a zero component at a parent.
    for a, b in [(1, 1), (1, 3), (5, 2), (4, 6), (5, 7)]:
        for c, d in [(1, 0), (0, 1), (3, 4), (2, 7)]:
            for t in range(17):
                value = max(
                    i * c + j * d
                    for i in range(t // a + 1)
                    for j in range((t - i * a) // b + 1)
                )
                assert lw.image(t, a, b, c, d) == value
                yield (1, a, b, c, d, t), (value,)
    # The originals include boards far too large to enumerate. Only the
    # four grid origins of the small representative enter the support map.
    for h, m in itertools.product(range(2, 6), [2, 9, (1 << 257) + 5]):
        z = lw.family(h, m)
        r = lw.reduce(*z)
        assert r is not None and r.center.waste == 1
        assert z.waste == (m - 1) ** 2
        src = lw.wheel(h, h + 1)
        lifted = r.lift(src)
        assert wk.check_grids(z, lifted) and len(lifted) == len(src)
        physical(z, lifted)
        for g, out in zip(src, lifted, strict=True):
            x, y, w, _, cols, rows = g
            yield (
                (2, h, h + 1, z.a, z.b, x, y, cols, rows, int(w == h)),
                tuple(out),
            )


def main(command=None, cwd=None):
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    command = command or ["lake", "env", "lean", "-j1", "--run", "LeastReplay.lean"]
    cwd = cwd or Path(__file__).resolve().parent / "lean"
    tests = list(cases())
    raw = "".join(" ".join(map(str, req)) + "\n" for req, _ in tests)
    out = subprocess.run(
        command, cwd=cwd, input=raw, text=True, stdout=subprocess.PIPE, check=True
    )
    count = Counter()
    for (req, expected), line in zip(tests, out.stdout.splitlines(), strict=True):
        got = tuple(map(int, line.split()))
        assert got == expected, (req, expected, got)
        count[req[0]] += 1
        if req[0] == 0 and not expected[-5]:
            count["excluded"] += 1
    assert 0 < count["excluded"] < count[0]
    print(
        f"{count[0]} reductions ({count['excluded']} arithmetic exclusions), "
        f"{count[1]} support values, {count[2]} lifted grids"
    )


if __name__ == "__main__":
    main()
