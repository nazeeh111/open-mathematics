"""A small independent audit of the local-to-global contradiction.

Eight possible messages (a,b,c). Position c is erased. A parity
p=a+b+c and the two repeated blocks (a,b,a) and (b,p,b) suffice.
Each 3-CNF is specified by its satisfying set: for each missing
assignment include the unique full-width clause forbidding it.
All pairs of unrestricted word lists, including inconsistent
repetitions, are tested. This exercises the deterministic implication
conditional on the paths, not the large random sampler.
"""
from itertools import product


def project(a, b):
    return a + 2*b + 4*a


def positions(x):
    return x & 1, (x >> 1) & 1, x.bit_count() & 1


def direct(x):
    a, b, p = positions(x)
    return project(a, b), project(b, p)


def equal_columns(words):
    # The middle position can have the same column as either copy.
    # A list may contain words impossible for a repeated position.
    return any(all((i >> j & 1) == (i >> 1 & 1)
                   for i in range(8) if words >> i & 1) for j in (0, 2))


def decode(ab, bp):
    # A core is represented by one fresh bit. Binary recovery of c
    # uses all three surviving coordinates with multiplicity mod two.
    mask = 0
    for left, middle, right in product((0, 1), repeat=3):
        b = left if ab else middle
        p = b if bp else right
        x = left + 2*b + 4*(left ^ b ^ p)
        mask |= 1 << x
    return mask


def audit():
    images = {(ab, bp): decode(ab, bp) for ab, bp in product((False, True), repeat=2)}
    equal = list(map(equal_columns, range(256)))
    constraints = list(map(direct, range(8)))
    failed = nontrivial = 0
    for u, v in product(range(256), repeat=2):
        joint = sum(1 << x for x, (i, j) in enumerate(constraints)
                    if u >> i & 1 and v >> j & 1)
        image = images[equal[u], equal[v]]
        # The clauses forbidding the individual points of this image
        # are present in every formula with no satisfying decoded point.
        # Their conjunction and both named blocks must be impossible.
        if joint & ~image:
            raise ArithmeticError((u, v, joint, image))
        count = 1 << (8-image.bit_count())
        failed += count
        if joint:
            nontrivial += count-1  # remove the unsatisfiable formula
    # A pair of separately consistent clauses need not be jointly extendible.
    mask, pos, neg = 0b1001, 0b1010, 0b0011
    if not (pos & mask and neg & mask and pos & neg and not mask & pos & neg):
        raise ArithmeticError("joint-extension negative control")
    return 256**3, failed, nontrivial


if __name__ == "__main__":
    totals = audit()
    if totals != (16777216, 306448, 142359):
        raise ArithmeticError(totals)
    print("Formula/list combinations, contradictions, nontrivial cases", totals)
