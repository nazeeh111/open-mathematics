"""Exact support of Pauli matrix elements for the Shi et al. seven-site seed."""
from collections import Counter
from itertools import combinations, product

SITES = range(7)
TRITS = tuple(product(range(3), repeat=7))
TRIT_ID = {v: i for i, v in enumerate(TRITS)}
C_SHIFT = (1, 2, 1, 0, 0, 0, 0)
ZERO = (0,) * 7
GEN = (0b0011101, 0b0100111, 0b1001110)


def simplex():
    words = {0}
    for row in GEN:
        words |= {w ^ row for w in words}
    return words


def cosets():
    code = simplex()
    representative = [min(w ^ c for c in code) for w in range(128)]
    words = sorted(set(representative))
    labels = [words.index(w) for w in representative]
    return words, labels


def add(a, b, factor=1):
    return tuple((x + factor*y) % 3 for x, y in zip(a, b))


def error_masks(sites):
    return [sum(a << i for i, a in zip(sites, bits))
            for bits in product(range(2), repeat=len(sites))]


def ternary_mask(triples):
    return sum(1 << TRIT_ID[t] for t in set(triples))


def local_ternary_space(sites):
    vectors = {ZERO}
    for i in sites:
        for row in (tuple(int(j == i) for j in SITES),
                    tuple(int((j-i) % 7 not in (0, 1, 6)) for j in SITES)):
            vectors = {add(v, row, a) for v in vectors for a in range(3)}
    return vectors


def allowed_differences():
    """The ternary labels allowed for each pair of binary quotient labels."""
    reps, labels = cosets()
    size = len(reps)
    allowed = [[(1 << len(TRITS)) - 1 for _ in reps] for _ in reps]
    for sites in combinations(SITES, 3):
        on_cut = error_masks(sites)
        trivial = {labels[m] for m in on_cut}
        opposite = {labels[m ^ 127] for m in on_cut}
        space = local_ternary_space(sites)
        assert len(space) == 3**6
        same_mask = ternary_mask(space)
        cross_mask = ternary_mask(add(v, C_SHIFT, sign) for v in space for sign in (1, -1))
        for x in range(size):
            for z in range(size):
                if x in trivial and z in trivial:
                    allowed[x][z] &= ~same_mask
                if x in opposite and z in trivial | opposite:
                    allowed[x][z] &= ~cross_mask
    return allowed


def character_support():
    """Nonzero bare-seed characters, including the extra ternary branch phase."""
    code = simplex()
    branches = {word ^ (127 if a else 0): a for a in range(2) for word in code}
    reps, _ = cosets()
    support = {}
    for x, z in product(reps, repeat=2):
        coefficients = Counter()
        for word, ket_branch in branches.items():
            moved = word ^ x
            if moved in branches:
                bra_branch = branches[moved]
                coefficients[bra_branch - ket_branch, ket_branch] += (-1)**((word & z).bit_count())
        # For κ = 0, the two coefficients add. For κ ≠ 0,
        # 1 and the nontrivial cube root are linearly independent over ℚ.
        support[x, z] = {
            (delta, k)
            for delta, k in product((-1, 0, 1), range(3))
            if (coefficients[delta, 0] + coefficients[delta, 1] if k == 0
                else coefficients[delta, 0] or coefficients[delta, 1])
        }
    return support


def local_ternary_phases(sites):
    vectors = {(0,) * 8}
    for i in sites:
        for row in (tuple(int(j == i) for j in SITES) + (0,),
                    tuple(-int((j-i) % 7 not in (0, 1, 6)) for j in SITES) + (C_SHIFT[i],)):
            vectors = {add(v, row, a) for v in vectors for a in range(3)}
    return vectors


def exact_allowed_differences():
    """Use raw binary branch sums and the complete ternary quotient (t, κ)."""
    reps, labels = cosets()
    support = character_support()
    allowed = [[(1 << (3 * len(TRITS))) - 1 for _ in reps] for _ in reps]
    for sites in combinations(SITES, 3):
        on_cut = error_masks(sites)
        space = local_ternary_phases(sites)
        assert len(space) == 3**6
        forbidden = {
            (delta, k): sum(
                1 << (3 * TRIT_ID[add(v[:7], C_SHIFT, delta)] + (v[7] + k) % 3)
                for v in space
            )
            for delta, k in product((-1, 0, 1), range(3))
        }
        quotient_errors = {labels[m] for m in on_cut}
        for (x, z), shifts in support.items():
            if not shifts:
                continue
            mask = 0
            for shift in shifts:
                mask |= forbidden[shift]
            for ex, ez in product(quotient_errors, repeat=2):
                new_x = labels[x ^ reps[ex]]
                new_z = labels[z ^ reps[ez]]
                allowed[new_x][new_z] &= ~mask
    return allowed

def main():
    allowed = allowed_differences()
    exact = exact_allowed_differences()
    assert not any(mask for row in allowed for mask in row)
    assert not any(mask for row in exact for mask in row)
    print("Projected sufficient test", 16**2 * 3**7, "classes,",
          sum(mask.bit_count() for row in allowed for mask in row), "compatible")
    print("Full Pauli quotient", 16**2 * 3**8, "classes,",
          sum(mask.bit_count() for row in exact for mask in row), "compatible")


if __name__ == "__main__":
    main()
