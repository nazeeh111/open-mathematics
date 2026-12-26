"""Adversarial checks on real rows, signs, coupling margins and loss endpoints."""

from contextlib import redirect_stdout
from functools import partial
from io import StringIO
from pathlib import Path
from runpy import run_path
from unittest.mock import patch

here = Path(__file__).resolve().parent
first = run_path(str(here / "proof.py"))
second = run_path(str(here / "forward.py"))


def must_fail(test, label):
    try:
        with redirect_stdout(StringIO()):
            test()
    except (AssertionError, ArithmeticError):
        print("Rejected", label)
    else:
        raise ArithmeticError("Accepted " + label)


def main():
    cases = {(k, n): (c, rows) for k, n, c, rows in first["records"]()}
    for n, i, j, v, desc in [
        (3, 0, 0, 1, "duplicate cell"),
        (12, 0, 1, 1, "cutoff outside plateau"),
        (14, 0, 2, 1, "displaced tangent"),
        (37, 0, 3, 0, "inverted price"),
        (41, -1, 3, 0, "zero price"),
    ]:
        c, data = cases[2, n]
        rows = [list(row) for row in data]
        if desc == "duplicate cell":
            v = rows[1][0]
        rows[i][j] = v
        for reader, check in [
            ("backward", first["certify"]),
            ("forward", second["audit"]),
        ]:
            must_fail(partial(check, 2, n, c, rows), reader + " " + desc)
    # Breaking a trial tie by one unit of the input scale must be detected.
    c, data = cases[2, 12]
    rows = [list(row) for row in data]
    pos = next(i for i in range(1, len(rows)) if rows[i - 1][3] == rows[i][3])
    rows[pos][3] -= 1
    must_fail(lambda: first["certify"](2, 12, c, rows), "changed tied height")
    with redirect_stdout(StringIO()):
        endpoints = {n: first["certify"](2, n, *cases[2, n]) for n in (41, 42)}
        projected = {n: second["audit"](2, n, *cases[2, n]) for n in (41, 42)}
    must_fail(
        lambda: first["adjacent"](2, 42, endpoints[42], endpoints[41], True),
        "claim that the two optimum trials can be coupled",
    )
    must_fail(
        lambda: second["couple"](2, 42, projected[42], projected[41], True),
        "construction for the incompatible optimum trials",
    )
    joint = list(first["records"]("joint.txt"))
    done = {(2, n): z for n, z in endpoints.items()}
    test = first["radius"]
    for i in (0, 1):
        copy = joint.copy()
        a, b, c, rows, sigma = copy[i]
        copy[i] = (a, b, c, rows, -sigma)
        with patch.dict(test.__globals__, records=lambda _, copy=copy: iter(copy)):
            must_fail(partial(test, done), "reversed bonus at " + str(b))
    # Offset both input brackets by 10^-29. The low side breaks the dual
    # separator, the high side breaks feasibility of the supplied witness.
    for sign in (-1, 1):

        def shifted(z, sign=sign):
            w, x, y, r = z
            return (w, x, y, r + sign * 10**11)

        altered = {k: shifted(z) for k, z in done.items()}
        must_fail(partial(test, altered), "shifted ratio brackets " + str(sign))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    main()
