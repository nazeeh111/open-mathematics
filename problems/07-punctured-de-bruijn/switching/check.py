"""Check whole-coset switches of trace words via two exact correlation formulas."""

from math import gcd


def field_powers(degree):
    period = (1 << degree) - 1
    for modulus in range((1 << degree) + 1, 1 << (degree + 1), 2):
        powers = []
        value = 1
        while True:
            powers.append(value)
            value <<= 1
            if value >> degree:
                value ^= modulus
            if value == 1:
                break
        if len(powers) == period:
            return modulus, powers
    raise ValueError(f"No primitive modulus of degree {degree}")


def trace_of_power(exponent, step, terms, powers):
    value = 0
    for _ in range(terms):
        value ^= powers[exponent % len(powers)]
        exponent *= step
    return value


def doubling_orbits(size):
    unseen = set(range(size))
    while unseen:
        orbit = 0
        index = min(unseen)
        while index in unseen:
            unseen.remove(index)
            orbit |= 1 << index
            index = 2 * index % size
        yield orbit


def switch_masks(blocks):
    masks = [0]
    for block in blocks:
        masks += [mask | block for mask in masks]
    return masks


def rotate(mask, distance, size):
    distance %= size
    limit = (1 << size) - 1
    return ((mask << distance) & limit) | (mask >> (size - distance))


def decimate(word, step, period):
    return [(word >> (i * step % period)) & 1 for i in range(period)]


def window_test(word, degree, period):
    mask = (1 << degree) - 1
    hits = []
    coverage = set()
    for step in range(1, period):
        if gcd(step, period) != 1:
            continue
        bits = decimate(word, step, period)
        state = 0
        for bit in bits[-degree:]:
            state = (state << 1) | bit
        successors = {}
        for bit in bits:
            successors[state] = bit
            state = ((state << 1) | bit) & mask
        coverage.add(len(successors) - (0 in successors))
        if len(successors) == period and 0 not in successors:
            feedback = sum(successors[1 << j] << j for j in range(degree))
            linear = all((state & feedback).bit_count() % 2 == bit
                         for state, bit in successors.items())
            hits.append((step, linear))
    return hits, sorted(coverage)


def gmw_word(powers, subfield_degree, relative_degree, exponent):
    logarithms = {value: index for index, value in enumerate(powers)}
    q = 1 << subfield_degree
    word = 0
    for i in range(len(powers)):
        inner_trace = trace_of_power(i, q, relative_degree, powers)
        if inner_trace:
            bit = trace_of_power(exponent * logarithms[inner_trace], 2, subfield_degree, powers)
            word |= bit << i
    return word


def affine_witness(word, target, period):
    for step in range(1, period):
        if gcd(step, period) != 1:
            continue
        decimated = sum(bit << i for i, bit in enumerate(decimate(word, step, period)))
        for shift in range(period):
            if rotate(decimated, shift, period) == target:
                return step, shift
    return None


def check(m, relative_degree, unrestricted=False):
    degree = m * relative_degree
    q = 1 << m
    modulus, powers = field_powers(degree)
    period = len(powers)
    points = period // (q - 1)
    logarithms = {value: exponent for exponent, value in enumerate(powers)}
    word = sum(
        trace_of_power(i, 2, degree, powers) << i
        for i in range(period)
    )
    hyperplane = sum(
        1 << i
        for i in range(points)
        if trace_of_power(i, q, relative_degree, powers) == 0
    )
    lag_hyperplanes = [
        rotate(hyperplane, -logarithms[1 ^ powers[lag]], points)
        for lag in range(1, period)
    ]
    lift = sum(1 << (points * column) for column in range(q - 1))
    blocks = (1 << i for i in range(points)) if unrestricted else doubling_orbits(points)
    masks = switch_masks(blocks)

    weights_and_ideal = []
    balanced = 0
    for switch in masks:
        switched_word = word ^ (switch * lift)
        weight_pass = switched_word.bit_count() == (period + 1) // 2
        assert weight_pass == (switch.bit_count() == q * (switch & hyperplane).bit_count())
        if not weight_pass:
            continue
        balanced += 1
        ideal = True
        for lag, lag_hyperplane in enumerate(lag_hyperplanes, 1):
            moved = switch ^ rotate(switch, -lag, points)
            expected = -1 - 2 * (q * (moved & lag_hyperplane).bit_count() - moved.bit_count())
            direct = period - 2 * (switched_word ^ rotate(switched_word, lag, period)).bit_count()
            assert direct == expected
            ideal &= direct == -1
        if ideal:
            weights_and_ideal.append(switch)

    assert 0 in weights_and_ideal
    scope = "all" if unrestricted else "doubling orbits"
    print(f"q={q} k={relative_degree} modulus={modulus:#x} points={points} "
          f"scope={scope} switches={len(masks)} balanced={balanced} ideal={len(weights_and_ideal)}")


    for switch in weights_and_ideal:
        if not switch:
            continue
        switched_word = word ^ (switch * lift)
        hits, coverage = window_test(switched_word, degree, period)
        print(f"  switch={switch:#x} window hits={hits} nonzero window counts={coverage}")
        assert all(linear for _, linear in hits)
        if (m, relative_degree) == (2, 3):
            gmw = gmw_word(powers, 3, 2, 3)
            witness = affine_witness(gmw, switched_word, period)
            assert witness is not None
            print(f"  affine witness from the F8 GMW cube: step={witness[0]} shift={witness[1]}")


if __name__ == "__main__":
    check(2, 2, unrestricted=True)
    check(3, 2, unrestricted=True)
    check(2, 3)
    check(2, 4)
    check(3, 3)
