"""Generate the two signed terminal comparisons used by the Lean application."""

import sys
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
S = 10**16
D = 10**35


def near(x, y):
    return (x + y // 2) // y


def table(n, raw, c, low):
    count = n - 2
    sign = D // 20000 if n == 41 else -D // 1000
    order = [i for i, *_ in raw]
    q = {i: near(t, 10**34) for i, _, t, _ in raw}
    price = {i: near(d, 10**15) for i, _, _, d in raw}
    for _ in range(600):
        gain = {}
        run = near(c, 10**15)
        left = 0
        for i in order:
            run += near((q[i] - left) * price[i], S)
            gain[i] = run
            left = q[i]
        first = [run]
        second = [2 * run + sign]
        for i in range(count):
            j = i + count
            price[i] = first[i]
            first.append(first[i] + gain[i] - near(q[i] * price[i], S))
            price[j] = second[i] - first[i + 1]
            second.append(second[i] + gain[j] - near(q[j] * price[j], S))
    g = [near(v, D // S) for v in first]
    h = [near(v, D // S) for v in second]
    h[0] = 2 * g[0] + sign // (D // S)
    tiles = []
    last = 0
    for i in order:
        j = i % count
        costs = (g[j + 1], 0, g[j]) if i < count else (h[j + 1], g[j + 1], h[j])
        tiles.append((last, q[i], *costs, 0))
        last = q[i]

    def rejects(t):
        return (
            n * (S + count * t) * S
            - 2 * S * S
            - 2 * count * t * S
            - count * (count + 1) * t * t
        ) * (S - t) ** count

    a, b, *_ = tiles[order.index(count)]
    z = near(rejects(a) - rejects(b), S ** (n - 1))
    args = [n - 3, last, g[0], h[0], z, g[-1], h[-1], near(S * 10**40, low)]
    return args, tiles


def render(n, args, tiles):
    rows = ",\n".join("    ⟨" + ", ".join(map(str, row)) + "⟩" for row in tiles)
    a = " ".join(map(str, args[:5]))
    b = " ".join(map(str, args[5:]))
    return f"""import Prophet58.TurnTest

/-! Integer input for the calibrated comparison at {n} observations.
Regenerate with the ancillary encoder. -/
namespace Prophet58.Turn
open Band
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def tiles{n} : List Tile :=
  [
{rows}
  ]

theorem checked{n} : check {a}
    {b} tiles{n} = true := by
  decide +kernel

end Prophet58.Turn
"""


def generate():
    cert = run_path(str(base / "proof.py"))
    for k, n, c, rows in cert["records"]():
        if k == 2 and n in (41, 42):
            *_, low = cert["certify"](k, n, c, rows)
            args, tiles = table(n, rows, c, low)
            yield f"TurnData{n}", render(n, args, tiles)


def check(root):
    items = dict(generate())
    assert set(items) == {"TurnData41", "TurnData42"}
    for name, content in items.items():
        if (root / (name + ".lean")).read_text() != content:
            raise ArithmeticError(name)
        print("Matched", name)


if __name__ == "__main__":
    if len(sys.argv) != 2 or not __debug__:
        raise SystemExit("Expected a Lean source directory and assertions enabled")
    check(Path(sys.argv[1]))
