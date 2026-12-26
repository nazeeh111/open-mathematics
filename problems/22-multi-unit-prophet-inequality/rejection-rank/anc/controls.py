"""Discriminating tests with intentionally false numerical inputs."""

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from pathlib import Path
from runpy import run_path
from unittest.mock import patch

anc = Path(__file__).resolve().parent
bracket = run_path(str(anc / "flow.py"))["bracket"]


def reject(test, what):
    try:
        with redirect_stdout(StringIO()):
            test()
    except (AssertionError, ArithmeticError):
        print("Rejected", what)
    else:
        raise RuntimeError("Accepted " + what)


def control():
    values = (anc / "flow.txt").read_text(encoding="ascii").split()
    for i, v, label in [
        (4, values[8], "duplicate state"),
        (3, 10**50, "inflated live credit"),
        (5, int(values[5]) // 2, "reduced selection probability"),
        (6, 1, "displaced supporting point"),
        (-1, 0, "zero terminal price"),
    ]:
        bad = values.copy()
        bad[i] = str(v)
        txt = "\n".join(" ".join(bad[j : j + 4]) for j in range(0, len(bad), 4))
        with patch.object(Path, "read_text", return_value=txt):
            reject(bracket, label)
    for module, name, key, value, label in [
        ("repair", "certify", "a", Fraction(1, 500), "excessive lower distance"),
        ("moves", "free", "w1", (2, 5, 8, 11, 16), "nonpivotal replacement"),
        ("integral", "enclose", "G", 4, "inadequate integration grid"),
        (
            "series",
            "check",
            "UNIT",
            (10**23 // 2, 10**23 // 2),
            "incorrect integrated square",
        ),
    ]:
        test = run_path(str(anc / (module + ".py")))[name]
        with patch.dict(
            test.__globals__, {key: value, **({"DEN": 64} if key == "G" else {})}
        ):
            reject(test, label)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    control()
