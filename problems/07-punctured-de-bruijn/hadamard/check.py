"""Exact checks for the transition formulas and the arbitrary-column example."""

from collections import Counter


def pack(values):
    return sum(value << index for index, value in enumerate(values))


def correlation(bits, period, lag):
    mask = (1 << period) - 1
    rotated = ((bits >> lag) | (bits << (period - lag))) & mask
    return period - 2 * (bits ^ rotated).bit_count()


def transition(order, feedback, state):
    tail = state >> 1
    new_bit = (state ^ (feedback >> tail)) & 1
    return tail | (new_bit << (order - 1))


def is_linear(outputs):
    dimension = (len(outputs) - 1).bit_length()
    return all(
        outputs[state] == combine_basis(outputs, state, dimension)
        for state in range(len(outputs))
    )


def combine_basis(outputs, state, dimension):
    value = 0
    for index in range(dimension):
        if state & (1 << index):
            value ^= outputs[1 << index]
    return value


def even_coordinates(order, feedback):
    outputs = []
    for state in range(1 << order):
        observations = []
        for _ in range(order):
            observations.append(state & 1)
            state = transition(order, feedback, transition(order, feedback, state))
        outputs.append(pack(observations))
    return outputs


def enumerate_registers(order):
    """Enumerate tables with zero fixed, retaining a full nonzero orbit."""
    half = 1 << (order - 1)
    period = 2 * half - 1
    failures = Counter()
    witnesses = {}
    for feedback in range(0, 1 << half, 2):
        state = 1
        cycle = []
        while True:
            cycle.append(state & 1)
            state = transition(order, feedback, state)
            if state == 1:
                break
        if len(cycle) != period:
            continue

        bits = pack(cycle)
        first_failure = next((
            lag for lag in range(1, period // 2 + 1)
            if correlation(bits, period, lag) != -1
        ), 0)
        failures[first_failure] += 1
        witnesses[first_failure] = (feedback, bits)

        table = [(feedback >> tail) & 1 for tail in range(half)]
        assert is_linear(even_coordinates(order, feedback)) == is_linear(table)
        signs = [1 - 2 * bit for bit in table]
        walsh = [
            sum(sign * (-1) ** ((tail & mask).bit_count() % 2)
                for tail, sign in enumerate(signs))
            for mask in range(half)
        ]
        tail_bits = order - 1
        assert half * (correlation(bits, period, order) + 1) == 2 * half * walsh[0]
        overlap = sum(
            walsh[interior | (1 << (tail_bits - 1))] * walsh[1 | (interior << 1)]
            for interior in range(1 << (tail_bits - 1))
        )
        assert half * (correlation(bits, period, order + 1) + 1) == 2 * overlap

    return dict(sorted(failures.items())), witnesses


def product(left, right):
    """Multiply field elements modulo X**6 + X + 1, encoded in binary."""
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left <<= 1
        if left & 64:
            left ^= 0x43
    return result


def power(value, exponent):
    result = 1
    while exponent:
        if exponent & 1:
            result = product(result, value)
        value = product(value, value)
        exponent >>= 1
    return result


def gmw_bit(value):
    relative_trace = value ^ power(value, 8)
    cube = power(relative_trace, 3)
    absolute_trace = cube ^ power(cube, 2) ^ power(cube, 4)
    assert absolute_trace in (0, 1)
    return absolute_trace


def check_arbitrary_columns():
    alpha_powers = [power(2, index) for index in range(63)]
    assert len(set(alpha_powers)) == 63 and 0 not in alpha_powers
    bits = pack(gmw_bit(value) for value in alpha_powers)
    assert bits.bit_count() == 32
    assert all(correlation(bits, 63, lag) == -1 for lag in range(1, 63))
    assert all(gmw_bit(power(value, 2)) == gmw_bit(value) for value in range(64))

    def labels(indices):
        return [
            pack(gmw_bit(product(alpha_powers[index], value)) for index in indices)
            for value in range(64)
        ]

    indices = (0, 9, 18, 1, 10, 19)
    arbitrary = labels(indices)
    assert len(set(arbitrary)) == 64
    consecutive = labels(range(6))
    collision = next(
        (left, right) for right in range(64) for left in range(right)
        if consecutive[left] == consecutive[right]
    )

    # Squaring acts by a permutation of Hadamard columns. Check whether
    # that row permutation is linear in the arbitrary six-column labels.
    reverse_labels = {label: value for value, label in enumerate(arbitrary)}
    square_permutation = [
        arbitrary[power(reverse_labels[label], 2)] for label in range(64)
    ]
    nonadditive = next(
        (a, b) for a in range(64) for b in range(a + 1, 64)
        if square_permutation[a ^ b] != square_permutation[a] ^ square_permutation[b]
    )
    a, b = nonadditive
    print("order 6 GMW support", hex(bits))
    print("bijective columns", indices)
    print("consecutive collision", collision, "at label", consecutive[collision[0]])
    print("squaring", (a, b, a ^ b), "maps to",
          (square_permutation[a], square_permutation[b], square_permutation[a ^ b]))


def main():
    for order in (4, 5):
        failures, witnesses = enumerate_registers(order)
        latest = max(failures)
        feedback, bits = witnesses[latest]
        print(f"order {order} first failed lags", failures)
        print("latest failure witness", hex(feedback), hex(bits))
    check_arbitrary_columns()


if __name__ == "__main__":
    main()
