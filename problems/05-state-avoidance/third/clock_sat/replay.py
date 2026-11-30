import argparse
from collections import deque

from synthesize import smt_problem, solve


def reconstruct(lengths, table):
    anchors = (0, 1, 1 + lengths[0], 1 + lengths[0] + lengths[1])
    clock = [0]
    gate = [1]
    for offset, period in zip(anchors[1:], lengths, strict=True):
        clock.extend(offset + (phase + 1) % period for phase in range(period))
        gate.extend(anchors[table[state - 1]] for state in range(offset, offset + period))
    return clock, gate


def connected(letters):
    count = len(letters[0])
    for root in range(count):
        seen = {root}
        queue = deque([root])
        while queue:
            state = queue.popleft()
            for letter in letters:
                target = letter[state]
                if target not in seen:
                    queue.append(target)
                    seen.add(target)
        if len(seen) != count:
            return False
    return True


def subset_search(letters):
    full = frozenset(range(len(letters[0])))
    seen = {full}
    queue = deque([(full, 0)])
    avoidance = None
    reset = None
    while queue:
        image, length = queue.popleft()
        if avoidance is None and 0 not in image:
            avoidance = length
        if reset is None and len(image) == 1:
            reset = length
        if avoidance is not None and reset is not None:
            break
        for letter in letters:
            child = frozenset(letter[state] for state in image)
            if child not in seen:
                queue.append((child, length + 1))
                seen.add(child)
    return avoidance, reset


def check(lengths, threshold, require_sync, expected, z3, timeout):
    problem, rows = smt_problem(lengths, threshold, require_sync=require_sync)
    result, table = solve(problem, rows, z3, timeout)
    assert result == expected, (lengths, threshold, expected, result)
    validation = ""
    if result == "sat":
        letters = reconstruct(lengths, table)
        assert connected(letters)
        distance, reset = subset_search(letters)
        if require_sync:
            assert distance is not None and distance >= threshold and reset is not None
            validation = f" full-DFA-distance={distance} synchronizing"
        else:
            assert distance is None and reset is None
            validation = " full-DFA-unavoidable unsynchronizing"
    periods = "/".join(map(str, lengths))
    assumption = "sync" if require_sync else "sync-relaxed"
    print(f"{periods} threshold={threshold} {assumption} {result}{validation}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--z3", default="z3")
    parser.add_argument("--timeout", type=int, default=60)
    args = parser.parse_args()
    cases = [
        ((2, 2, 5), 11, True, "sat"),
        ((2, 2, 5), 12, True, "unsat"),
        ((4, 4, 4), 25, False, "sat"),
        ((5, 3, 4), 25, False, "sat"),
        ((7, 8, 9), 25, True, "unsat"),
        ((9, 10, 11), 31, True, "unsat"),
        ((13, 19, 29), 62, True, "unsat"),
    ]
    tuples = (
        (2, 4, 5), (3, 4, 5), (5, 3, 3), (5, 5, 5), (5, 6, 7), (7, 8, 9),
        (9, 10, 11), (5, 8, 12), (1, 7, 11), (10, 15, 20), (11, 17, 23),
        (13, 19, 29), (24, 25, 26), (1, 40, 61), (29, 31, 37), (33, 44, 55),
    )
    cases.extend((t, 2 * sum(t) + 1, True, "unsat") for t in tuples)
    for lengths, threshold, require_sync, expected in cases:
        check(lengths, threshold, require_sync, expected, args.z3, args.timeout)


if __name__ == "__main__":
    main()
