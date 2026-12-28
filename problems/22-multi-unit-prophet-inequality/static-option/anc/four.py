"""A nine-row rational policy, a four-value law and two interval checks.

No nonlinear system, root finder or other certificate code is used.
The interval conclusions use the enclosures verified by envelope.py.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod

# Selection probability and pending selection mass in billionths.
# Before the first pass the two numbers must be identical.
ROWS = {
    "":    (278274753, 278274753),
    "S":   ( 71879925,  71879925),
    "R":   (486858669, 318558198),
    "SR":  (164242748, 108211598),
    "RS":  (164242748, 105673381),
    "RR":  (573825022, 161116040),
    "SRR": (388460741,  87939384),
    "RSR": (388460741,  81113311),
    "RRS": (388460741,  55391471),
}
D = 10**9
LEVELS = (F(1, 10**10), F("0.216441396"), F("0.563875348"))
HEIGHTS = (F("0.971253108")/LEVELS[0], F("0.015706204"), F("0.312767773"))


def insist(ok, what):
    if not ok:
        raise ArithmeticError(what)


def rows(error=0):
    """Bounds on (conditional mass of real row, takes, visit weight).

    Each block is either a real decision or the entire forced run.
    All masses are unnormalized. The missing skip can occur only in
    the first row, with unconditional probability (1-alpha)/3.
    """
    blocks = []
    seen = set()

    def step(word, sl, su, wl, wu):
        slots = 2-word.count("S")
        passes = 3-word.count("R")
        insist(0 <= sl <= su <= 1 and 0 < wl <= wu <= 1, "state")
        if slots == 0:
            return
        if passes == 0:
            l, h = slots-su, slots-sl
            blocks.append((l, h, l, h, wl, wu))
            return
        seen.add(word)
        alpha, A = ROWS[word]
        a, b = F(alpha-error, D), F(alpha+error, D)
        x, y = F(A-error, D), F(A+error, D)
        insist(0 < a <= b < 1, "edge probabilities")
        u, v = sl-(1-a)/3, su-(1-b)/3
        insist(0 < x <= y <= u <= v, "pending row feasibility")
        blocks.append((u, v, x, y, wl, wu))
        if "R" not in word:
            insist(sl == su == 1 and alpha == A, "first pass")
            step(word+"S", F(1), F(1), wl*a, wu*b)
            step(word+"R", F(2, 3), F(2, 3), wl*(1-b), wu*(1-a))
        else:
            insist(0 < a-y <= b-x <= 1-su, "completed row feasibility")
            blocks.append((1-su, 1-sl, a-y, b-x, wl, wu))
            step(word+"S", x/b, y/a, wl*a, wu*b)
            step(word+"R", (u-y)/(1-a), (v-x)/(1-b), wl*(1-b), wu*(1-a))

    step("", F(1), F(1), F(1), F(1))
    insist(set(ROWS) == seen and len(blocks) == 20, "history cover")
    return blocks


def base(blocks, q):
    lo = sum(wl*min(x, u*q) for u, v, x, y, wl, wu in blocks)
    hi = sum(wu*min(y, v*q) for u, v, x, y, wl, wu in blocks)
    return lo, hi


def prophet(q):
    return 4*q-4*q**3+2*q**4


def static(q, t):
    return min(q, t)*(4-4*t**2+2*t**3)


def whole_interval(blocks):
    # The mixture is concave on [0,1]. On each subinterval compare
    # its chord against a tangent to the prophet curve.
    t, target = F(1, 5), F("0.90036")
    grid = [base(blocks, F(i, 100))[0] for i in range(101)]
    for i in range(100):
        z = F(2*i+1, 200) if i >= 10 else F(0)
        for j in (i, i+1):
            q = F(j, 100)
            tangent = prophet(z)+(q-z)*(4-12*z**2+8*z**3)
            insist(99*grid[j]+static(q, t) >= 100*target*tangent, ("coverage", i, j))
    q, t = F("0.2164"), F("0.17")
    insist(99*base(blocks, q)[1]+static(q, t) < 100*F("0.9")*prophet(q), "negative example")


def benchmark():
    q0, q1, q2 = LEVELS
    x, y, z = HEIGHTS
    values = [x+y+z, y+z, z, F(0)]
    weights = [q0, q1-q0, q2-q1, 1-q2]
    insist(len(set(values)) == 4 and min(values) == 0, "values")
    insist(min(weights) > 0 and sum(weights) == 1, "probabilities")
    total = F(0)
    for word in product(range(4), repeat=4):
        best = sorted(values[i] for i in word)[-2:]
        total += sum(best)*prod(weights[i] for i in word)
    insist(total == sum(v*prophet(q) for v, q in zip(HEIGHTS, LEVELS)), "enumeration")
    return total


def all_static(maximum):
    # Every static policy earns at most (a+b*t)*(4-4*t^2+2*t^3)
    # on the displayed law. Check this quartic on [0,1] in Bernstein form.
    a, b = HEIGHTS[0]*LEVELS[0], HEIGHTS[1]+HEIGHTS[2]
    coeffs = [maximum-4*a, -4*b, 4*a, 4*b-2*a, -2*b]
    start = [sum(F(comb(i, j), comb(4, j))*coeffs[j] for j in range(i+1))
             for i in range(5)]

    def verify(row, depth):
        if min(row) > 0:
            return 1
        insist(depth < 22, "static upper bound")
        left, right = [row[0]], [row[-1]]
        while len(row) > 1:
            row = [(a+b)/2 for a, b in zip(row, row[1:])]
            left.append(row[0])
            right.append(row[-1])
        return verify(left, depth+1)+verify(right[::-1], depth+1)
    return verify(start, 0)


def check_table(blocks):
    # Link all lower and upper input numerals to the two Lean profiles.
    from pathlib import Path
    import re
    src = Path(__file__).with_name("Table.lean").read_text(encoding="utf-8")
    for name in ("lower", "upper"):
        section = src.split("def " + name + " : Table :=", 1)[1].split("]", 1)[0]
        data = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", section)]
        if name == "lower":
            wanted = [(x*w*D//1, u*w*D//1) for u, v, x, y, w, W in blocks]
        else:
            wanted = [(-((-y*W*D)//1), -((-v*W*D)//1)) for u, v, x, y, w, W in blocks]
        insist(len(data) == 20 and data == wanted, name + " table")
    for t in (F("0.20"), F("0.17")):
        c, d = prophet(t)*D, static(t, t)*D/t
        insist(c.denominator == d.denominator == 1 and f"({c},{d}) ::" in src, "static term")
    print("Both Lean tables and the two static terms match.")


def main():
    check_table(rows(1))
    P = benchmark()
    ceiling = F("0.900409")*P
    count = all_static(ceiling)
    print("Four values and 256 ordered samples. Static upper bound on", count, "intervals.")
    for error, label in [(0, "Rational rule"), (1, "Whole input box")]:
        blocks = rows(error)
        whole_interval(blocks)
        actual = sum(v*base(blocks, q)[1] for v, q in zip(HEIGHTS, LEVELS))
        insist(actual < ceiling, label + " upper bound")
        print(label, "covers 0.90036 with the 20 percent cutoff.")
        print(label, "falls below 0.9 on the test layer with the 17 percent cutoff.")
        print(label, "and every static rule are below 0.900409 on the four-value law.")


if __name__ == "__main__":
    main()
