"""Exact binary checks of the minor used to exclude lifts of the four-layer prefix."""
from itertools import permutations
from pathlib import Path

from check import read_network
from projections import drop, matchings, read, require, sorts
from suffix import outputs

HERE = Path(__file__).resolve().parent
R, S, U, V = 2, 15, 16, 17
F = ((0, 12), (1, 9), (3, 6), (4, 10), (5, 11), (7, 8), (13, 14))


def cube():
    return tuple(tuple((i, i+s) for i in range(16) if not i & s) for s in (1, 2, 4))


def network(name, n, d):
    return tuple(tuple(row) for row in read_network(HERE / f"networks/{name}.txt", n, d))


def embed(x, contacts):
    """Lift a word after the 17-wire prefix into an actual 18-wire cut.

    Here the two extra positions occur *after* the two cubes. Put a zero
    at U or a one at V to leave the other loose input arbitrary. If R
    is matched to a loose end, use that end as the pinned one. Otherwise
    avoid pinning the partner of S. Output renamings depend only on the
    matching, never on x.
    """
    hole = V if (R, V) in contacts or (R, U) not in contacts and (S, U) in contacts else U
    other = U + V - hole
    order = list(range(16)) + [other, hole]
    # Without an S contact, exchange the last two roles in M4.
    if (R, S) not in contacts and (S, other) not in contacts:
        order[S], order[16] = order[16], order[S]
    # Comparing R with the fixed zero moves it to U and the zero to R.
    if (R, U) in contacts:
        order[R], order[17] = order[17], order[R]
    bits = x | (int(hole == V) << 17)
    return sum(((bits >> k) & 1) << pos for k, pos in enumerate(order))


def symmetries():
    """Cube coordinate permutations, cube exchange, and simultaneous duality."""
    def rename(i, axes):
        return sum(((i >> k) & 1) << bit for k, bit in enumerate(axes))

    for a in permutations(range(3)):
        for b in permutations(range(3)):
            for switch in (0, 8):
                for flip in (0, 1):
                    yield tuple(8*(i//8) ^ switch ^ (7*flip) ^
                                rename(i, a if i < 8 else b) for i in range(16)) + (
                                    U ^ flip, V ^ flip)


def orbit(row):
    return {tuple(sorted(tuple(sorted((p[i], p[j]))) for i, j in row)) for p in symmetries()}


def audit():
    patterns = orbit(F)
    all_rows = {tuple(sorted(row+extra)) for row in patterns
                for extra in matchings([i for i in range(18) if all(i not in e for e in row)])}
    require((len(patterns), len(all_rows), sum(len(row) == 9 for row in all_rows)) ==
            (72, 720, 216), "orbit count")
    print("Fourth layer: 72 images of the seven gates, 720 matchings, 216 perfect")
    base = cube()
    cases = {"M4": (S, U), "M0": (R, S)}
    targets = {}
    for name, extra in cases.items():
        p = network(name, 17, 4)
        require(p == base + (F + (extra,),), "wrong minor")
        targets[name] = outputs(17, p)
    # The preceding three layers leave an independent sorted pair.
    stem = (base[0]+((U, V),),) + base[1:]
    require(len(outputs(18, stem)) == 20*20*3, "three-layer product")
    count = 0
    for contacts in matchings([R, S, U, V]):
        target = "M0" if (R, S) in contacts else "M4"
        states = outputs(18, stem + (F+contacts,))
        lifted = {embed(x, contacts) for x in targets[target]}
        require(len(lifted) == len(targets[target]) and lifted <= states,
                f"failed {target} embedding at {contacts}")
        count += 1
    require(count == 10, "missing fourth-layer matching")
    print(f"Verified 17-wire minor inclusion for {count} fourth-layer matchings")
    none = network("idle17", 17, 11)
    pair = network("paired17", 17, 11)
    require(none[:4] == base + (F,), "idle prefix")
    require(pair[:4] == base + (tuple(sorted(F+((R, S),))),), "paired prefix")
    require(none[4:] == pair[4:], "different seven-layer tails")
    # Swapping the last two roles embeds the M4 image into the idle case.
    movable = ((1 << 15) | (1 << 16))
    exchanged = {x ^ movable if (x & movable) in (1 << 15, 1 << 16) else x
                 for x in targets["M4"]}
    require(exchanged <= outputs(17, none[:4]), "no-contact inclusion")
    q = network("extension", 18, 11)
    require(drop(q, 17)[:4] == read(17)[:4], "wrong high projection")
    require(drop(q, 0)[:4] == network("M4", 17, 4), "wrong low projection")
    require(sorts(17, drop(q, 0)) and sorts(17, drop(q, 17)), "projection failure")
    print("Both projections of the 11-layer extension sort and have the specified openings")


if __name__ == "__main__":
    audit()
