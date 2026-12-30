"""Verify fixed-field codes and physical prefix coordinates."""

from collections import Counter
from dataclasses import replace
from unittest.mock import patch

from track_bounds import verify

from audit_stretch_large import family
from audit_stretch_layout import example
from track_stretch_code import lookup, read, write


def main():
    stats = Counter()
    for plan in (
        family(2),
        family(2**239 + 1),
        example(3, 11, 4, 29),
        example(3, 30, 8, 172),
        example(4, 15, 4, 21),
        example(3, 13, 5, 1),
    ):
        W = plan.base + plan.layered * plan.delta
        H = plan.height
        if plan.use_rotation and plan.upper < W:
            try:
                write(plan.upper, H, plan.a, plan.b, plan.count, plan)
            except ValueError:
                stats["cheaper rotation distinguished"] += 1
            else:
                raise AssertionError("accepted narrower board")
        for P in (plan, replace(plan, transpose=True)):
            A, B = (H, W) if P.transpose else (W, H)
            n = P.count
            raw = A, B, P.a, P.b, n
            with patch("track_stretch._block", side_effect=AssertionError("expanded")):
                code = write(*raw, P)
                assert read(*raw, code) == P
                assert verify(*raw, P)
                assert len(code) == 1 + 6 * (max(A, B) + 1).bit_length()
                assert read(A, B, P.b, P.a, n + 1, code) is None
                assert read(A - 1, B, P.a, P.b, n, code) is None
                assert read(A, B - 1, P.a, P.b, n, code) is None
                for bad in (
                    None,
                    True,
                    0,
                    code.encode(),
                    code[1:],
                    "0" + code,
                    code[:-1] + "2",
                    "0" * len(code),
                    "1" * len(code),
                ):
                    assert read(*raw, bad) is None
                    stats["malformed"] += 1
            if n == 4589 and not P.transpose:
                print("opening", code, "bits", len(code))
                assert lookup(*raw, code, 3000) == (16515, 1355, 129, 121)
            for i in (0, n // 2, n - 1):
                rect = lookup(*raw, code, i)
                x, y, w, z = rect
                assert (
                    0 <= x < x + w <= A and 0 <= y < y + z <= B and {w, z} == {P.a, P.b}
                )
                assert lookup(A, B, P.b, P.a, i + 1, code, i) == rect
                stats["prefix address"] += 1
            for i in (-1, True, n, n + 1):
                try:
                    lookup(*raw, code, i)
                except IndexError:
                    stats["invalid index"] += 1
                else:
                    raise AssertionError("invalid index accepted")
            stats["certificates"] += 1
    print(dict(stats))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    main()
