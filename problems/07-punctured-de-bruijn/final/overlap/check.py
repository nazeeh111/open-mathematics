"""Enumerate the sparse switches whose coordinate swaps preserve all supports."""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "flat"))
from escape15 import DEGREE, N, field, switch_graph, test_word


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def constraints(powers, logs, traces, positions):
    owner = [0] * (N + 1)
    for i, indices in enumerate(positions):
        for t in bits(indices):
            owner[powers[t]] = i
    directions = {}
    for x in powers:
        label = sum(traces[powers[(logs[x] + j) % N]] << j for j in range(DEGREE))
        if label.bit_count() == 1:
            j = label.bit_length() - 1
            directions[j] = powers[(logs[x] + j) % N]
    assert len(directions) == DEGREE
    deltas = {(v, k - j) for j, v in directions.items() for k in range(DEGREE) if k != j}
    req = [[0] * len(positions) for _ in positions]
    for v, delta in sorted(deltas):
        scaled = [0] + [powers[(logs[x] + delta) % N] for x in range(1, N + 1)]
        for x in powers:
            i = owner[x]
            if i == 0:
                continue
            a, b = owner[scaled[x]], owner[scaled[x ^ v]]
            if a != b:
                req[i][a] |= 1 << b
                req[i][b] |= 1 << a
    return req


def enumerate_closed(req, sizes):
    cap = (N + 1) // 4

    def close(state, pending, forbidden):
        while pending:
            if pending & forbidden:
                return None
            bit = pending & -pending
            pending ^= bit
            i = bit.bit_length() - 1
            state |= bit
            if sum(sizes[h] for h in bits(state)) >= cap:
                return None
            for h in bits(state):
                pending |= req[i][h] | req[h][i]
            pending &= ~state
        return state

    seed_closures = {
        i: closed for i in range(1, len(sizes))
        if (closed := close(0, 1 << i, 1)) is not None
    }
    seeds = sum(1 << i for i in seed_closures)

    def visit(state, available, forbidden):
        yield state
        for i in bits(available):
            bit = 1 << i
            available ^= bit
            if not state & bit:
                closed = close(state, seed_closures[i] & ~state, forbidden)
                if closed is not None:
                    yield from visit(closed, available, forbidden)
            forbidden |= bit

    print("nonzero orbit variables", len(sizes) - 1)
    print("admissible singleton seeds", len(seed_closures))
    print("singleton closure sizes in orbits", sorted(Counter(s.bit_count() for s in seed_closures.values()).items()))
    yield from visit(0, seeds, ((1 << len(sizes)) - 1) ^ seeds)


def main():
    powers, logs, squares = field()
    with redirect_stdout(StringIO()):
        traces, _, adjacency, positions = switch_graph(powers, logs, squares)
    sizes = [s.bit_count() for s in positions]
    req = constraints(powers, logs, traces, positions)
    count = overlapping = ideal = 0
    baseline = sum(traces[x] << t for t, x in enumerate(powers))
    for state in enumerate_closed(req, sizes):
        count += 1
        # Independently validate every encoded implication.
        assert all(not (req[i][h] & ~state) for i in bits(state) for h in bits(state))
        has_overlap = any(adjacency[i] & state for i in bits(state))
        overlapping += has_overlap
        switched = sum(positions[i] for i in bits(state))
        weight, windows, errors, failures, first_fail = test_word(baseline ^ switched)
        ideal += failures == 0
        print("orbits", list(bits(state)), "switch size", switched.bit_count(),
              "overlap", has_overlap, "weight", weight, "windows", windows,
              "feedback errors", errors, "failed lags", failures, "first failure", first_fail)
    print("closed switches", count, "overlapping", overlapping, "ideal", ideal)


if __name__ == "__main__":
    main()
