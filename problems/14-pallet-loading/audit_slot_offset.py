"""Check the exact additive offset when the side bound is removed.

These are counterexamples to unqualified slot uniqueness. They are
ordinary exact tilings of a full-period square, outside the short
window hypotheses. Run after building the Lean project.
"""

from collections import Counter
from pathlib import Path
from subprocess import run

from audit_cell_lean import require

from audit_mixed_lean import pixels


def full_period_examples():
    """At the square of one period both tables acquire unit entries."""
    for a, b in ((2, 3), (3, 4), (4, 5)):
        p = a * b
        header = (a, b, p, p) + (0, 0, 0, 0, 1, 0) * 4 + (0,) * (p * p)
        expected = [1] * (2 * p)
        for u, v in ((a, b), (b, a)):
            grids = [(i, j, u, v) for i in range(0, p, u) for j in range(0, p, v)]
            require(len(grids) == p)
            occupied = Counter(x for t in grids for x in pixels(t))
            require(len(occupied) == p * p and max(occupied.values()) == 1)
            for m, n in ((a, b), (b, a)):
                counts = Counter(
                    (x % v, y % u) for x, y, w, h in grids if (w, h) == (n, m)
                )
                offset = (p - sum(counts.values())) // p
                require(
                    [counts[i, j] + offset for i in range(m) for j in range(n)]
                    == [1] * p
                )
        yield header, expected


def shifted_examples():
    """Highly repeated nonzero slots distinguish the shift from saturation."""
    for a, b in ((2, 3), (3, 5)):
        p = a * b
        for u, v in ((a, b), (b, a)):
            step = (1 + (v - 1) // u) * u
            reps = 2 * p + 1
            w, h = u, v + step * (reps - 1)
            occupied = Counter(
                x for j in range(reps) for x in pixels((0, step * j, u, v))
            )
            require(max(occupied.values()) == 1 and len(occupied) == reps * p)
            holes = tuple(
                int((x, y) not in occupied) for y in range(h) for x in range(w)
            )
            given = (a, b, w, h) + (0, 0, 0, 0, 1, 0) * 4 + holes
            value = []
            for m, n in ((a, b), (b, a)):
                if (u, v) == (n, m):
                    value.extend([reps] + [0] * (p - 1))
                else:
                    value.extend([2] * p)
            yield given, value


def compare(command, work):
    rows = list(full_period_examples()) + list(shifted_examples())
    payload = "".join(" ".join(map(str, row)) + "\n" for row, _ in rows)
    result = run(
        command, cwd=work, input=payload, text=True, check=False, capture_output=True
    )
    require(result.returncode == 0, result.stderr[:500])
    lines = result.stdout.splitlines()
    require(len(lines) == len(rows))
    for i, ((_, expected), line) in enumerate(zip(rows, lines)):
        got = list(map(int, line.split()))
        require(got == expected, i, got, expected)
    print(
        "Large windows:",
        len(rows),
        "records,",
        sum(len(out) for _, out in rows),
        "offset entries agree.",
    )


if __name__ == "__main__":
    compare(
        ["lake", "env", "lean", "--run", "CellTableReplay.lean"],
        Path(__file__).resolve().parent / "lean",
    )
