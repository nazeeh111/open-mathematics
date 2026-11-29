"""Compute the Jones polynomial and reduced mod-2 Khovanov rank from a PD."""

from collections import Counter
from fractions import Fraction
from math import comb

from spherogram import Link


def resolution(diagram, mask):
    """The list of sets of edge labels in the resolved circles."""
    parent = list(range(2 * len(diagram)))

    def representative(edge):
        while edge != parent[edge]:
            edge = parent[edge]
        return edge

    for crossing, ports in enumerate(diagram):
        parity = (mask >> crossing) & 1
        for port in (parity, parity + 2):
            start = representative(ports[port])
            end = representative(ports[(port + 1) % 4])
            parent[start] = end
    circles = {}
    for edge in range(len(parent)):
        circles.setdefault(representative(edge), set()).add(edge)
    return list(circles.values())


def jones(diagram, writhe):
    polynomial = Counter()
    for mask in range(1 << len(diagram)):
        loops = len(resolution(diagram, mask)) - 1
        for i in range(loops + 1):
            ex = len(diagram) - 2 * mask.bit_count() + 2 * loops - 4 * i - 3 * writhe
            assert ex % 4 == 0
            polynomial[-ex // 4] += (-1) ** ((loops - writhe) % 2) * comb(loops, i)
    return {k: v for k, v in sorted(polynomial.items()) if v}


def smoothing_map(source, dest, label):
    """Apply the F2 Frobenius multiplication or comultiplication."""
    images = [[i for i, target in enumerate(dest) if target & circle]
              for circle in source]
    result = 0
    split = None
    for j, affected in enumerate(images):
        is_x = (label >> j) & 1
        if len(affected) == 2:
            split = (*affected, is_x)
            continue
        index, = affected
        if is_x and (result >> index) & 1:
            return ()
        result |= is_x << index
    if split is None:
        return (result,)
    a, b, is_x = split
    if is_x:
        return (result | 1 << a | 1 << b,)
    return (result | 1 << a, result | 1 << b)


def reduced_khovanov(diagram):
    crossings = len(diagram)
    n_states = 1 << crossings
    states = [resolution(diagram, mask) for mask in range(n_states)]
    dimensions = [0] * (crossings + 1)
    starts = []
    for mask, circles in enumerate(states):
        # Arc 0 lies on circle 0 by construction. Give this circle the label x.
        assert 0 in circles[0]
        degree = mask.bit_count()
        starts.append(dimensions[degree])
        dimensions[degree] += 1 << (len(circles) - 1)

    pivots = [{} for _ in range(crossings)]
    for mask, circles in enumerate(states[:-1]):
        degree = mask.bit_count()
        columns = [0] * (1 << (len(circles) - 1))
        for j in range(crossings):
            if (mask >> j) & 1:
                continue
            target = mask | 1 << j
            for index, column in enumerate(columns):
                for label in smoothing_map(circles, states[target], 1 | (index << 1)):
                    assert label & 1
                    column ^= 1 << (starts[target] + (label >> 1))
                columns[index] = column
        for column in columns:
            while column:
                pivot = column.bit_length()
                if pivot not in pivots[degree]:
                    pivots[degree][pivot] = column
                    break
                column ^= pivots[degree][pivot]
    ranks = [len(basis) for basis in pivots]
    return dimensions, ranks, sum(dimensions) - 2 * sum(ranks)


def ratio_at_minus_one(polynomial):
    value = sum(a * (-1) ** (k % 2) for k, a in polynomial.items())
    deriv = sum(k * a * (-1) ** ((k - 1) % 2) for k, a in polynomial.items())
    return Fraction(deriv, value)


def main():
    trefoil = Link(braid_closure=[1, 1, 1])
    control = jones(trefoil.PD_code(), sum(c.sign for c in trefoil.crossings))
    assert control == {1: 1, 3: 1, 4: -1}
    assert ratio_at_minus_one(control) == Fraction(-8, 3)
    assert Fraction(-2, 8) - ratio_at_minus_one(control)/12 == Fraction(-1, 36)
    assert reduced_khovanov(trefoil.PD_code())[2] == 3
    assert reduced_khovanov(Link("4_1").PD_code())[2] == 5
    for name in ("11n36", "11n44"):
        link = Link(name)
        diagram = link.PD_code()
        polynomial = jones(diagram, sum(c.sign for c in link.crossings))
        ratio = ratio_at_minus_one(polynomial)
        dims, ranks, dimension = reduced_khovanov(diagram)
        assert ratio == Fraction(-120, 67) and dimension == 67
        print(name, "Jones polynomial coefficients:", polynomial)
        print("Reduced F2 Khovanov chain dimensions:", dims)
        print("Differential ranks:", ranks, "homology rank:", dimension)
        print("Jones derivative ratio:", ratio)

    casson = Fraction(-2, 8) - Fraction(-120, 67)/12
    lens = -Fraction(66 * 65, 24 * 67)
    print("Casson–Walker Y, Casson–Walker lens and Delta''(1):",
          casson, lens, 2 * 67 * (casson - lens))
    assert casson == Fraction(-27, 268)
    assert 2 * 67 * (casson - lens) == 344


if __name__ == "__main__":
    main()
