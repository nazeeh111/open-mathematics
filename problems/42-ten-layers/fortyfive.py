"""All nine restrictions of the ten-layer example with 45 errors."""
from projections import apply, drop, dual, errors, mark, masks, require
from subdiagrams import minimum, retained, subdiagrams
from weighted import network


def one(net, pair):
    marked = mark(net, 18, pair)
    core = drop(drop(marked, 17), 0)
    x = masks(18)
    bad = errors(apply(marked, x))
    high = (bad & ~(x[0] | x[17])).bit_count()
    low = (bad & x[0] & x[17]).bit_count()
    base = errors(apply(core, masks(16))).bit_count()
    require(2*base+high+low == bad.bit_count() == 45, "wrong endpoint slices")
    number = 0
    intact = False
    for omit, cost in subdiagrams(16, core, 22):
        old = retained(core, omit)
        require(errors(apply(old, masks(16))).bit_count() == cost, "bad interior count")
        target = 45-2*cost
        h = minimum(16, old, 10, 1, target)
        l = minimum(16, dual(old, 16), 10, 1, target)
        require(h+l >= target, "smaller sum of separate minima")
        if not omit:
            intact = True
            require((cost, h, l) == (base, high, low), "bad intact price")
        number += 1
    require(intact, "intact diagram missing")
    return base, high, low, number


def audit():
    net = network("fortyfive18")[:10]
    expected = {
        (1, 6): (2, 7, 34, 36), (2, 13): (2, 21, 20, 84),
        (3, 17): (4, 21, 16, 130), (4, 11): (0, 25, 20, 78),
        (5, 10): (0, 25, 20, 78), (7, 12): (2, 21, 20, 84),
        (8, 14): (2, 31, 10, 116), (9, 18): (2, 21, 20, 92),
        (15, 16): (2, 21, 20, 92),
    }
    observed = {}
    for i, j in net[0]:
        key = i+1, j+1
        observed[key] = one(net, (i, j))
        print("Marked", key, *observed[key], flush=True)
    require(observed == expected and sum(x[-1] for x in observed.values()) == 790,
            "wrong marking census")


if __name__ == "__main__":
    audit()
