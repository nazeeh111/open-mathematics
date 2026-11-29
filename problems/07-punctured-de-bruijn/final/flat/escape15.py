"""Test normalized disjoint trace-word switches for X^15+X+1."""
from collections import Counter

N = (1 << 15) - 1
DEGREE = 15
MODULUS = 0x8003


def field():
    powers = []
    x = 1
    for _ in range(N):
        powers.append(x)
        x <<= 1
        if x > N:
            x ^= MODULUS
    assert x == 1 and len(set(powers)) == N
    logs = [-1] * (N + 1)
    for i, x in enumerate(powers):
        logs[x] = i
    squares = [0] + [powers[(2 * logs[x]) % N] for x in range(1, N + 1)]
    return powers, logs, squares


def switch_graph(powers, logs, squares):
    # For this trinomial, the dual-direction formula gives span(1, alpha).
    # Verify it independently by building the trace labels and dual directions.
    traces = []
    for x in range(N + 1):
        bit = 0
        for _ in range(DEGREE):
            bit ^= x
            x = squares[x]
        assert bit in (0, 1)
        traces.append(bit)

    def multiply_power(x, j):
        return powers[(logs[x] + j) % N] if x else 0

    labels = [sum(traces[multiply_power(x, j)] << j for j in range(DEGREE))
              for x in range(N + 1)]
    assert len(set(labels)) == N + 1
    directions = {multiply_power(labels.index(1 << j), j) for j in range(DEGREE)}
    assert directions == {1, 3}

    H = {0}
    for x in directions:
        for _ in range(DEGREE):
            H |= {h ^ x for h in H}
            x = squares[x]
    assert {squares[h] for h in H} == H
    representative = [min(x ^ h for h in H) for x in range(N + 1)]
    reps = sorted(set(representative))
    orbit_id = {}
    orbit_sizes = []
    for x in reps:
        if x in orbit_id:
            continue
        i = len(orbit_sizes)
        orbit_sizes.append(0)
        while x not in orbit_id:
            orbit_id[x] = i
            orbit_sizes[i] += 1
            x = representative[squares[x]]
        assert orbit_id[x] == i

    owner = [orbit_id[r] for r in representative]
    assert owner[0] == 0 and orbit_sizes[0] == 1
    adjacency = [0] * len(orbit_sizes)
    word_positions = [0] * len(orbit_sizes)
    for t, x in enumerate(powers):
        i = owner[x]
        word_positions[i] |= 1 << t
        for j in range(1, DEGREE):
            k = owner[powers[(t + j) % N]]
            adjacency[i] |= 1 << k
            adjacency[k] |= 1 << i

    eligible = [i for i in range(1, len(orbit_sizes)) if not (adjacency[i] >> i & 1)]
    # Independently verify the self-conflicts by multiplying each point set.
    orbit_points = [set() for _ in orbit_sizes]
    for x, i in enumerate(owner):
        orbit_points[i].add(x)
    direct_eligible = [
        i for i, points in enumerate(orbit_points) if i
        and all(points.isdisjoint(multiply_power(x, j) for x in points)
                for j in range(1, DEGREE))
    ]
    assert direct_eligible == eligible
    print("H", sorted(H), "dimension", len(H).bit_length() - 1)
    print("cosets", len(reps), "orbit sizes", sorted(Counter(orbit_sizes).items()))
    print("looped nonzero orbits", len(orbit_sizes) - 1 - len(eligible))
    print("eligible orbits", len(eligible), "sizes", sorted(Counter(orbit_sizes[i] for i in eligible).items()))
    print("eligible conflicting pairs", sum((adjacency[i] >> k) & 1
                                           for i in eligible for k in eligible if i < k))
    print("eligible orbit representatives", [[x for x in reps if orbit_id[x] == i] for i in eligible])
    return traces, eligible, adjacency, word_positions


def independent_sets(remaining, adjacency, word_positions, switched=0):
    yield switched
    while remaining:
        bit = remaining & -remaining
        remaining ^= bit
        i = bit.bit_length() - 1
        yield from independent_sets(remaining & ~adjacency[i], adjacency,
                                    word_positions, switched | word_positions[i])


def test_word(word):
    weight = word.bit_count()
    repeated = word | (word << N)
    mask = (1 << DEGREE) - 1
    overlaps = repeated >> DEGREE
    windows = {}
    for _ in range(N):
        state = repeated & mask
        assert state and state not in windows
        windows[state] = overlaps & 1
        repeated >>= 1
        overlaps >>= 1
    taps = sum(windows[1 << j] << j for j in range(DEGREE))
    errors = sum((u & taps).bit_count() % 2 != bit for u, bit in windows.items())

    period_mask = (1 << N) - 1
    first_fail = None
    failures = 0
    for lag in range(1, N):
        rotation = ((word << lag) & period_mask) | (word >> (N - lag))
        distance = (word ^ rotation).bit_count()
        if distance != (N + 1) // 2:
            failures += 1
            if first_fail is None:
                first_fail = (lag, N - 2 * distance)
    return weight, len(windows), errors, failures, first_fail


def main():
    powers, logs, squares = field()
    traces, eligible, adjacency, word_positions = switch_graph(powers, logs, squares)
    baseline = sum(traces[x] << i for i, x in enumerate(powers))
    candidates = sum(1 << i for i in eligible)
    total = ideal = 0
    for switched in independent_sets(candidates, adjacency, word_positions):
        total += 1
        weight, windows, errors, failures, first_fail = test_word(baseline ^ switched)
        ideal += (failures == 0)
        print("switch size", switched.bit_count(), "weight", weight, "windows", windows,
              "feedback errors", errors, "failed lags", failures, "first failure", first_fail)
        if first_fail is not None:
            lag, correlation = first_fail
            changed = {x for t, x in enumerate(powers) if switched >> t & 1}
            translated = {powers[(logs[x] - lag) % N] for x in changed}
            modified_pairs = changed ^ translated
            negative_before = sum(traces[x ^ powers[(logs[x] + lag) % N]]
                                  for x in modified_pairs)
            assert -1 - 2 * (len(modified_pairs) - 2 * negative_before) == correlation
            print("first-failure pairs changed", len(modified_pairs),
                  "negative before switching", negative_before)
    print("independent sets", total, "ideal words", ideal)


if __name__ == "__main__":
    main()
