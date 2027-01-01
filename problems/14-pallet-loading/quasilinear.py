"""Check a binary pallet request with a short certificate in the waste."""

from collections import Counter
from typing import NamedTuple

import elongated as strip
import transport_assembly as window
import waste_kernel as wk


class Task(NamedTuple):
    plan: wk.Reduction
    board: wk.Instance
    method: str
    answer: bool | None
    minimum_bytes: int
    maximum_bytes: int


def classify(A, B, u, v, n):
    """Choose the method and size limits in polynomial bit time."""
    plan = wk.reduce_pallet(A, B, u, v, n)
    if plan.answer is not None:
        return Task(plan, plan.core, plan.reason, plan.answer, 0, 0)
    x, y, a, b, count = plan.core
    z = wk.Instance(max(x, y), min(x, y), a, b, count)
    W, H, P = z.W, z.H, a * b
    if z.waste < max(wk.deficit(z, a), wk.deficit(z, b)):
        return Task(plan, z, "residues after reduction", False, 0, 0)
    alpha = H * pow(a, -1, b) % b
    beta = H * pow(b, -1, a) % a
    if H <= a * alpha + b * beta + P:
        mode = "columns"
        lo, hi = strip.limits_core(*z)
    elif W * H >= 400 * a * P * P:
        return Task(plan, z, "long strips", True, 0, 0)
    else:
        mode = "windows"
        lo, hi = window.limits_core(*z)
    return Task(plan, z, mode, None, (lo + 7) // 8, (hi + 7) // 8)


def encode(A, B, u, v, n, grids=(), stats=None):
    """For a geometric proof supply kernel grids in the reduction's axis order."""
    z = classify(A, B, u, v, n)
    if z.answer is not None:
        if z.answer and not grids:
            return b""
        raise ValueError("arithmetic case requires acceptance and no grids")
    codec = strip if z.method == "columns" else window
    return codec.encode(A, B, u, v, n, grids, stats)


def decode(A, B, u, v, n, raw, stats=None):
    """Original grids, () on arithmetic acceptance, or None on rejection."""
    if type(raw) is not bytes:
        return None
    try:
        task = classify(A, B, u, v, n)
        if not task.minimum_bytes <= len(raw) <= task.maximum_bytes:
            return None
        if task.answer is not None:
            return () if task.answer else None
        codec = strip if task.method == "columns" else window
        grids = codec.decode(A, B, u, v, n, raw, stats)
        if grids and wk.check_grids(task.plan.original, grids):
            return grids
    except (ValueError, ArithmeticError):
        return None
    return None


def verify(A, B, u, v, n, raw):
    return decode(A, B, u, v, n, raw) is not None


def decide(A, B, u, v, n):
    """Exact decision. A small cut uses a frontier search. Otherwise enumerate.

    The latter exponential search is included for the running-time theorem.
    It is normally impractical. The verifier itself never needs this search.
    """
    task = classify(A, B, u, v, n)
    if task.answer is not None:
        return task.answer
    z = task.board
    if z.H // z.a <= 18 * (z.waste + 1):
        return wk.solve_core(z) is not None
    codec = strip if task.method == "columns" else window
    for size in range(task.minimum_bytes, task.maximum_bytes + 1):
        for value in range(1 << (8 * size)):
            if codec.decode_core(*z, value.to_bytes(size, "big")) is not None:
                return True
    return False


def main():
    import argparse
    from pathlib import Path

    def integer(text):
        return int(text, 2 if text.lower().startswith("0b") else 10)

    p = argparse.ArgumentParser(description=__doc__)
    for field in ("A", "B", "a", "b", "n"):
        p.add_argument(field, type=integer)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument(
        "--decide",
        action="store_true",
        help="exact exponential search, for small cases only",
    )
    mode.add_argument("--word", type=Path, help="hexadecimal bytes of the witness")
    args = p.parse_args()
    instance = args.A, args.B, args.a, args.b, args.n
    try:
        raw = bytes.fromhex(args.word.read_text("ascii")) if args.word else b""
        task = classify(*instance)
    except (ValueError, OSError) as err:
        p.error(str(err))
    if args.decide:
        print("yes" if decide(*instance) else "no")
        return
    stats = Counter()
    result = decode(*instance, raw, stats)
    if result is None:
        print("infeasible by arithmetic" if task.answer is False else "word rejected")
    elif not result:
        print("accepted by arithmetic |", task.method)
    else:
        print(
            task.method,
            "|",
            stats["data bits"],
            "data bits |",
            len(result),
            "original grids |",
            args.n.bit_length(),
            "bits in the count",
        )


if __name__ == "__main__":
    main()
