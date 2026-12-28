"""Independent sharp brackets from policies and ordinary finite laws.

Run with Python 3.10+ and its standard library. No nonlinear solver,
source tables, real arithmetic package or precomputed value is imported.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

D = 10**12
RARE = 10**16
# A decision threshold for each (slots, passes) and a tangency point
# in the interval immediately to its right. Both are in units of 1/D.
FOUR = [
    (1, 2, 148917039483, 228508935199),
    (1, 1, 312182727222, 388145069201),
    (2, 2, 481681253543, 574338976944),
    (2, 1, 624418832852, 676361900874),
]
FIVE = [
    (1, 3,  71879924855, 110012158043),
    (1, 2, 164242748487, 211760038417),
    (2, 3, 278274752721, 342315532339),
    (1, 1, 388460741198, 435615905022),
    (2, 2, 486858669486, 541578839572),
    (2, 1, 573825021904, 608266791437),
]
# Rare reward coefficient followed by the heights of the ordinary layers.
Y4 = [292757324379, 379469494510, 91930011132, 287539483378, 620530505490]
Y5 = [294101965412, 330456160800, 355023546703, 76955464929,
      107943476496, 324035535137, 568020988367]


def test(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def lower_bound(n, data, target):
    policy = {(j, b): Q(c, D) for j, b, c, t in data}
    points = [Q(0), *sorted(policy.values()), Q(1)]
    contacts = [Q(0)] + [Q(t, D) for j, b, c, t in data]
    test(len(policy) == len(data) == 2*(n-2), "policy shape")

    def count(q, slots, passes):
        if slots == 0:
            return 0
        if passes == 0:
            return slots*q
        p = policy[slots, passes]
        return (min(p, q) + p*count(q, slots-1, passes)
                + (1-p)*count(q, slots, passes-1))

    for a, b, t in zip(points, points[1:], contacts):
        test(a <= t <= b and a < b, "tangency interval")
        f = 2 - 2*(1-t)**n - n*t*(1-t)**(n-1)
        slope = n*(1-t)**(n-2)*(1+(n-2)*t)
        for q in [a, b]:
            test(count(q, 2, n-2) >= target*(f + (q-t)*slope), "policy lower bound")
    return len(contacts)


def ordinary(data, heights):
    knots = [0] + [t for _, _, _, t in data] + [D]
    values = [sum(heights[i:]) for i in range(1, len(heights)+1)]
    weights = [(b-a)*(RARE-1) for a, b in zip(knots, knots[1:])]
    # Cancel a common reward and weight scale only when forming the ratio.
    values.append(RARE * heights[0])
    weights.append(D)
    test(sum(weights) == D*RARE, "probabilities")
    return values, weights


def ratio(n, values, weights):
    test(len(values) == len(weights) and min(weights) > 0, "weights")
    test(max(values) > 0 and min(values) >= 0, "nonnegative positive mean")
    mass = sum(weights)
    future = [0, 0, 0]
    for step in range(n):
        nxt = [0]
        for slots in (1, 2):
            nxt.append(sum(w * max(future[slots], v*mass**step + future[slots-1])
                           for v, w in zip(values, weights)))
        future = nxt
    # Enumerate ordered samples. Both totals have denominator mass**n.
    offline = 0
    for state in product(range(len(values)), repeat=n):
        high = sorted(values[i] for i in state)[-2:]
        offline += sum(high) * prod(weights[i] for i in state)
    return Q(future[2], offline)


def main():
    for n, table, heights, floor in [(4, FOUR, Y4, 9068805166), (5, FIVE, Y5, 8918499087)]:
        l, u = Q(floor, 10**10), Q(floor+1, 10**10)
        tests = lower_bound(n, table, l)
        law = ordinary(table, heights)
        actual = ratio(n, *law)
        test(l <= actual < u, "ordinary-law upper bound")
        print(f"{n} draws, {2*tests} endpoint tests, {len(law[0])**n} ordered samples")
        print(f"{floor} <= 10^10 v(2,{n}) < {floor+1}")
    rise = [ratio(n, [0, 1, 2], [1, 1, 1]) for n in (4, 5)]
    test(rise == [Q(117, 125), Q(16, 17)] and rise[0] < rise[1], "fixed-law rise")
    print("Uniform law on 0,1,2", *rise)
    print("Both independent brackets passed.")


if __name__ == "__main__":
    main()
