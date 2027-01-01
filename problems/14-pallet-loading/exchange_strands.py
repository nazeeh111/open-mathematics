"""One mandatory change of order on every odd scale. See phase-strands.tex."""

from pathlib import Path

from phase_strands import Layout, check_layout
from short_strands import Hole, extract, read, verify
from waste_kernel import Grid, Instance


def word():
    bits = Path(__file__).with_name("exchange-212.bits").read_text("ascii").removesuffix("\n")
    if len(bits) != 212 or set(bits) - {"0", "1"}:
        raise ValueError("expected exactly 212 digits")
    return bits


def example(a):
    """Return the wide board, four physical grids and two prescribed gaps."""
    if type(a) is not int or a < 5 or a % 2 != 1:
        raise ValueError("expected an odd integer at least 5")
    b = a + 2
    W = b * b
    c = b * ((a + 1) // 2)
    z = Instance(W, a + b, a, b, 2 * a + 6)
    grids = (
        Grid(0, 0, b, a, c // b, 1),
        Grid(c, b, b, a, (W - c) // b, 1),
        Grid(1, a, a, b, (c - 1) // a, 1),
        Grid(c, 0, a, b, (W - 3 - c) // a, 1),
    )
    return z, Layout(grids, ((0, a, 1, b), (W - 3, 0, 3, b)))


def prescribed(z):
    W, H, a, b, n = z
    return (Hole(0, 1, b, a), Hole(W - 3, W, b, 0))


def check(condition):
    if not condition:
        raise ArithmeticError("exchange replay failed")


def replay(a):
    z, expected = example(a)
    raw = word()
    events, holes, bits = extract(z, expected)
    check(holes == prescribed(z) and bits == raw)
    layout = read(z, events, holes, raw, max_edits=0)
    check(check_layout(z, layout))
    check(sorted(layout.grids) == sorted(expected.grids))
    check(layout.vacancies == expected.vacancies)
    # The narrow board still fits four tiles when their gaps are free.
    b = z.b
    small = Instance(2 * b, a + b, a, b, 4)
    check(not verify(small, (), prescribed(small), raw, max_edits=0))
    ordinary = Layout((Grid(0, 0, b, a, 2, 1), Grid(0, a, a, b, 2, 1)), ((2 * a, a, 4, b),))
    check(check_layout(small, ordinary))
    return z, layout


if __name__ == "__main__":
    for a in (5, 7, 11, (1 << 4096) + 1):
        z, L = replay(a)
        if a < 100:
            print(f"{z.W} by {z.H} | {z.n} tiles | exchange at {z.b * ((a + 1) // 2)}")
        else:
            print(f"Same 212 bits | {z.n.bit_length()}-bit tile count | {len(L.grids)} grids")
