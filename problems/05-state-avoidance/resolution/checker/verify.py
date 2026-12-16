from collections import deque
from functools import lru_cache
from itertools import product
from random import Random


M = 512
D = 20 * M
N = 2 * D + 1
Q = 0
Z = D + 1
ACTIVE = D - 2 * M
FIRST_DELAYED = ACTIVE - M + 1
LAST_DELAYED = ACTIVE + M - 1
ANCHORS = (Q, Z, *range(1, M + 1))


def transitions():
    clock = [Q]
    clock.extend(1 + (phase + 1) % D for phase in range(D))
    clock.extend(Z + (phase + 1) % D for phase in range(D))
    gate = [Z]
    for phase in range(D):
        if phase < ACTIVE or phase >= ACTIVE + M:
            gate.append(1 + phase % M)
        else:
            index = phase - ACTIVE
            gate.append(Q if index & 8 == 0 else 1 + (2 * index) % M)
    gate.extend(1 if phase == ACTIVE else Q for phase in range(D))
    assert len(clock) == len(gate) == N
    return tuple(clock), tuple(gate)


CLOCK, GATE = transitions()
CLOCK_POWERS = [CLOCK]
for _ in range((D - 1).bit_length() - 1):
    prior = CLOCK_POWERS[-1]
    CLOCK_POWERS.append(tuple(prior[prior[state]] for state in range(N)))


def actual_gate(state, phase):
    for position, row in enumerate(CLOCK_POWERS):
        if phase & (1 << position):
            state = row[state]
    return GATE[state]


def apply_sequence(initial, phases):
    state = initial
    for phase in phases:
        state = actual_gate(state, phase)
    return state


def reachable(rows, start):
    queue = deque((start,))
    seen = {start}
    while queue:
        source = queue.popleft()
        for row in rows:
            for destination in row(source):
                if destination not in seen:
                    seen.add(destination)
                    queue.append(destination)
    return seen


def check_strong_connectivity():
    incoming = [[] for _ in range(N)]
    for row in (CLOCK, GATE):
        for source, destination in enumerate(row):
            incoming[destination].append(source)
    forward = reachable((lambda x: (CLOCK[x], GATE[x]),), Q)
    backward = reachable((incoming.__getitem__,), Q)
    assert forward == backward == set(range(N))


def rotate_word(amount):
    return amount % M, 0


def delete_word(anchor):
    offset = 1 - M
    return (*rotate_word(-anchor - offset), ACTIVE + offset, 0, *rotate_word(anchor))


def check_reset():
    full = set(GATE)
    assert full == set(ANCHORS)
    word_cost = 1
    for anchor in range(M):
        phases = delete_word(anchor)
        for state in ANCHORS:
            expected = Z if state == 1 + anchor else state
            assert apply_sequence(state, phases) == expected
        full = {apply_sequence(state, phases) for state in full}
        word_cost += sum(phase + 1 for phase in phases)
    assert full == {Q, Z}
    phases = ACTIVE, *delete_word(0)
    full = {apply_sequence(state, phases) for state in full}
    word_cost += sum(phase + 1 for phase in phases)
    assert full == {Z}
    return word_cost


@lru_cache(maxsize=None)
def check_window(phase):
    k = phase - ACTIVE
    assert actual_gate(Q, phase) == Z
    assert actual_gate(Z, phase) == (1 if k == 0 else Q)
    for index in range(M):
        lookup = index + k
        if 0 <= lookup < M:
            want = Q if lookup & 8 == 0 else 1 + (2 * lookup) % M
        else:
            want = 1 + (lookup % M)
        assert actual_gate(1 + index, phase) == want


def bit_history(initial, offsets, rotations):
    current = initial
    history = 0
    queries = []
    for offset, rotation in zip(offsets, rotations):
        lookup = (current + rotation) % M + offset
        history *= 2
        if 0 <= lookup < M:
            history += 1
            queries.append(lookup)
            current = (2 * lookup) % M
        else:
            current = lookup % M
    return history, queries


def scan_histories(offsets, rotations):
    previous = None
    start = 0
    best = (0, 0)
    cuts = 0
    for x in range(M):
        history, _ = bit_history(x, offsets, rotations)
        if previous is not None and history != previous:
            cuts += 1
            if x - start > best[1] - best[0]:
                best = start, x
            start = x
        previous = history
    if M - start > best[1] - best[0]:
        best = start, M
    return cuts, best


def choose_residue(constants):
    residue = 0
    for i in reversed(range(len(constants))):
        required = int(i + 1 != len(constants))
        observed = (((1 << i) * residue + constants[i]) >> 3) & 1
        if observed != required:
            residue |= 1 << (3 - i)
    return residue


def check_bit_assignment():
    count = 0
    for length in range(1, 5):
        for constants in product(range(16), repeat=length):
            residue = choose_residue(constants)
            assert 0 <= residue < 16
            for i, constant in enumerate(constants):
                actual = (((1 << i) * residue + constant) >> 3) & 1
                assert actual == int(i + 1 != length)
            count += 1
    return count


def check_affine_cuts():
    count = 0
    for slope in (1, 2, 4):
        # Constants equaling one another modulo slope differ by a cyclic
        # shift of x, so one constant per residue class suffices.
        assert M % slope == 0
        for constant in range(slope):
            for offset in range(1 - M, M):
                marks = [0 <= slope * x + constant + offset < M
                         for x in range(M // slope)]
                period_cuts = sum(mark != marks[i - 1] for i, mark in enumerate(marks))
                assert slope * period_cuts <= 2 * slope
                count += 1
    return count


def protected_trajectory(offsets, rotations):
    assert offsets[-1] == 0 and len(offsets) <= 4
    cuts, (start, end) = scan_histories(offsets[:-1], rotations[:-1])
    theoretical_cuts = sum(2 * 3**i for i in range(len(offsets) - 1))
    assert cuts <= theoretical_cuts and end - start >= 16
    history, queried = bit_history(start, offsets, rotations)
    constants = tuple((location - (1 << i) * start) % M
                      for i, location in enumerate(queried))

    residue = choose_residue(constants)
    source = start + (residue - start) % 16
    assert source < end
    source_history, source_queries = bit_history(source, offsets, rotations)
    assert source_history == history
    assert tuple(((1 << i) * source + constant) % M
                 for i, constant in enumerate(constants)) == tuple(source_queries)
    assert all(location & 8 for location in source_queries[:-1])
    assert source_queries[-1] & 8 == 0

    state = 1 + source
    for step, (offset, rotation) in enumerate(zip(offsets, rotations)):
        phase = ACTIVE + offset
        check_window(phase)
        state = apply_sequence(state, (*rotate_word(rotation), phase))
        if step + 1 != len(offsets):
            assert 1 <= state <= M
    assert state == Q
    return cuts, end - start


def adversarial_schedules():
    # Include every window boundary as the unique earlier event, with no rotation.
    for offset in range(1 - M, M):
        yield (offset, 0), (0, 0)

    for offsets in product((1 - M, -M // 2, 0, M // 2, M - 1), repeat=3):
        for rotations in product((0, M // 3, 2 * M // 3), repeat=3):
            yield (*offsets, 0), (*rotations, M // 5)

    random = Random(211003)
    pool = []
    for _ in range(3600):
        offsets = tuple(random.randrange(1 - M, M) for _ in range(3)) + (0,)
        rotations = tuple(random.randrange(M) for _ in range(4))
        score = scan_histories(offsets[:-1], rotations[:-1])
        pool.append((score[0], -(score[1][1] - score[1][0]), offsets, rotations))
        yield offsets, rotations

    # Refine schedules maximizing the number of cuts and balancing the longest block.
    pool.sort(reverse=True)
    for _, _, offsets, rotations in pool[:24]:
        for i in range(3):
            for change in (-17, -8, -4, -2, -1, 1, 2, 4, 8, 17):
                updated = offsets[i] + change
                if 1 - M <= updated < M:
                    yield (*offsets[:i], updated, *offsets[i + 1:]), rotations
        for i in range(4):
            for change in (-17, -8, -4, -2, -1, 1, 2, 4, 8, 17):
                updated = (rotations[i] + change) % M
                yield offsets, (*rotations[:i], updated, *rotations[i + 1:])


def main():
    check_strong_connectivity()
    print(f"strong connectivity: {N} states in both searches")
    reset_cost = check_reset()
    print(f"reset: actual word of length {reset_cost} reaches guard anchor")
    for phase in range(FIRST_DELAYED, LAST_DELAYED + 1):
        check_window(phase)
    print(f"delayed phases: all {LAST_DELAYED - FIRST_DELAYED + 1} actions at "
          f"exponents {FIRST_DELAYED} through {LAST_DELAYED} checked against the binary rows")

    for phase in (*range(FIRST_DELAYED), *range(LAST_DELAYED + 1, D)):
        assert actual_gate(Q, phase) == Z and actual_gate(Z, phase) == Q
        for index in range(M):
            assert actual_gate(1 + index, phase) == 1 + ((index + phase) % M)
    print(f"normal phases: all {D - (LAST_DELAYED - FIRST_DELAYED + 1)} actions "
          "checked against the binary rows")

    print(f"bit assignment: all {check_bit_assignment()} tuples of low constants")
    print(f"affine cut lemma: {check_affine_cuts()} window, slope and constant-class choices")

    tested = 0
    maximum_cuts = 0
    shortest_longest = M
    for offsets, rotations in adversarial_schedules():
        cuts, longest = protected_trajectory(offsets, rotations)
        maximum_cuts = max(maximum_cuts, cuts)
        shortest_longest = min(shortest_longest, longest)
        tested += 1
    print(f"schedules: {tested} actual q trajectories verified, "
          f"maximum cuts {maximum_cuts}, minimum longest interval {shortest_longest}")

    lower = 1 + 5 * (FIRST_DELAYED + 1)
    proposed = 2 * N - 2
    assert lower > proposed
    print(f"ordinary lower bound {lower}, conjectured bound {proposed}, excess {lower - proposed}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This checker requires assertions. Run python3 -B verify.py without -O.")
    main()
