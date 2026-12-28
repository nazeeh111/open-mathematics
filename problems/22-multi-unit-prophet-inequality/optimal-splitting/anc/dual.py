"""A second check of the five-to-four split using rational lines.

Uses only contact enclosures (checked by check.py) and the value
brackets (also checked independently by brackets.py). This calculation
has no root finder. Its test cutoffs need not be optimal.
"""
from ast import Assign, Name, literal_eval, parse
from fractions import Fraction as Q
from pathlib import Path

# Divide these centers by 10^12. The error is less than 10^-12.
X = [110012158043, 211760038417, 342315532339,
     435615905022, 541578839572, 608266791437]
CELLS = ["13", "12", "23", "11", "22", "21"]
# Each row lists the three trial cuts and two cuts used to rule out clipping.
# Entries are exact multiples of 10^-10. Letters indicate virtual decisions.
LINES = {
    "":    (0, 0, 0, 10**10, 0),
    "S":   (0, 0, 0, 10**10, 0),
    "R":   (5406375788, 5406375788, 5453360782, 5869803814, 5453360782),
    "SR":  (1975497847, 1975497847, 2043416533, 2142344126, 2043416533),
    "RS":  (2001319515, 2001319515, 2065961305, 1894849295, 2313171288),
    "RR":  (7158869003, 7158869003, 7194762745, 6037743490, 7194762745),
    "SRR": (5690592561, 5730606667, 5764082812, 4014022201, 5764082812),
    "RSR": (5823429000, 5863310957, 5862408108, 3543649051, 8397984900),
    "RRS": (6215491090, 6254620490, 6316163457, 3487794544, 9038429675),
}


def need(test, message):
    if not test:
        raise ArithmeticError(message)


def prob(a, b):
    def F(x):
        return 6*x*x - 8*x**3 + 3*x**4
    return F(b)-F(a)


def first(a, b):
    def G(x):
        return 4*x**3 - 6*x**4 + Q(12, 5)*x**5
    return G(b)-G(a)


def unnormalized(a, b, t):
    # Integrate in the transformed cutoff coordinate, not the original label.
    def J(x, j):
        start = max(x, t)
        if not start:
            return Q(0)
        return ((start**(j+1)-t**(j+1))/(j+1)
                + x**5 * (start**(j-4)-1)/(4-j))
    u, v, w = [Q(24, 5)*(J(b, j)-J(a, j)) for j in (1, 2, 3)]
    return v-w, u-2*v+w


def band(word):
    i = CELLS.index(str(2-word.count("S")) + str(3-word.count("R")))
    a = Q(X[i-1], 10**12) if i else Q(0)
    b = Q(X[i], 10**12)
    eps = Q(1, 10**12)
    inner = (a+eps if a else a, b-eps)
    outer = (a-eps if a else a, b+eps)
    den_l, den_h = prob(*inner), prob(*outer)
    alpha = first(*inner)/den_h, first(*outer)/den_l
    need(0 < alpha[0] < alpha[1] < 1, "invalid cutoff bounds")
    return inner, outer, den_l, den_h, alpha


def estimates(word, t, beta=False):
    small, large, den_l, den_h, (al, au) = band(word)
    if beta:
        def cap(x):
            return min(Q(1), (1-t)*x/(t*(1-x))) if t else Q(1)
        l, h = cap(al), cap(au)
        return al*l*l, au*h*h, (1-au)*Q(2, 3)*l**3, (1-al)*Q(2, 3)*h**3
    a, b = unnormalized(*small, t)
    c, d = unnormalized(*large, t)
    return a/den_h, c/den_l, b/den_h, d/den_l


def call_bound(word, t):
    _, au, rl, _ = estimates(word, t)
    return (1-t)*au-t*rl


def no_clip(word, state):
    if word.count("S") == 2 or word.count("R") == 3:
        return Q(1)
    al, au = band(word)[-1]
    hl, hu = 1-au, 1-al
    u = state - hu/3
    need(u > Q(1, 600), ("possible clipping", word))
    t, t2 = [Q(x, 10**10) for x in LINES[word][3:]]
    # Lower support lines for the two row masses. These bounds hold
    # simultaneously for every admissible assignment.
    put = t*(1-hl/3) - al + call_bound(word, t)
    s = (t*u-put)/au
    r = ((1-t2)*u-call_bound(word, t2))/hu
    return min(u, no_clip(word+"S", s), no_clip(word+"R", r))


def bounds(word, state, rule):
    # Return a primal upper bound at 'state' and the slope and intercept
    # of a global lower supporting line for the cost.
    if word.count("S") == 2:
        return Q(0), Q(0), Q(0)
    if word.count("R") == 3:
        return state, Q(1), Q(0)
    al, au = band(word)[-1]
    hl, hu = 1-au, 1-al
    t = Q(LINES[word][rule], 10**10)
    beta = rule == 0 or (rule == 1 and len(word) != 3)
    a, A, b, B = estimates(word, t, beta)
    need(0 <= a <= A and 0 <= b <= B, "tail integrals")
    v, l, c = bounds(word+"S", min(1, A/al), rule)
    w, h, d = bounds(word+"R", min(1, B/hl), rule)
    missing = max(0, state - hl/3 - a - b)
    price = l*t + h*(1-t)
    need(0 <= l <= h <= 1 and c <= 0 and d <= 0, "line order")
    debit = (h-l)*((1-t)*A-t*b)
    offset = au*c + hu*d - price*hu/3 - debit
    return au*v + hu*w + missing, price, offset


def same_inputs():
    # Read only literal input data, without executing the first program.
    tree = parse(Path(__file__).with_name("check.py").read_text(encoding="utf-8"))
    inputs = {s.targets[0].id: literal_eval(s.value) for s in tree.body
              if isinstance(s, Assign) and isinstance(s.targets[0], Name)
              and s.targets[0].id in ("X5", "CASES")}
    need(inputs["X5"] == X, "different contact centers")
    need([f"{j}{b}" for j, b in inputs["CASES"][5][0]] == CELLS, "different cells")


def main():
    same_inputs()
    floor = no_clip("", Q(1))
    need(floor > Q(1973, 10**6), "printed minimum")
    print("All unclipped masses exceed", floor*10**6//1, "millionths")
    r, R = Q(8918499087, 10**10), Q(8918499088, 10**10)
    mid = [(r+Q(9068805166, 10**10))/2, (R+Q(9068805167, 10**10))/2]
    values = []
    for i, label in enumerate(["beta", "last", "sorted"]):
        high, slope, intercept = bounds("", Q(1), i)
        low = slope + intercept
        need(0 < low <= high < 2*(1-R)/3, "loss ordering")
        a = r + (2*(1-r)/3-high)/4
        b = R + (2*(1-R)/3-low)/4
        outer = ((899328677, 899328679), (899401344, 899401345),
                 (899726264, 899726266))[i]
        need(outer[0] <= a*10**9 <= b*10**9 <= outer[1], "printed bounds")
        print(label, "in billionths", a*10**9//1, -(-b*10**9//1))
        values.append((a, b))
    beta, last, best = values
    need(r < beta[0] and beta[1] < mid[0] and mid[1] < last[0]
         and last[1] < best[0] and best[1] < Q(9, 10), "midpoint or 90% test")
    print("Support and cost tests passed with the certified contact inputs.")


if __name__ == "__main__":
    main()
