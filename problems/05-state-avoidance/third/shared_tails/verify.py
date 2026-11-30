from collections import deque
from pathlib import Path


def graph(length, tails, anchors, destinations, gate):
    assert len(destinations) == tails
    assert len(gate) == 1 + length + tails
    clock = (0, *range(2, length + 1), 1, *destinations)
    return clock, tuple(anchors[output] for output in gate)


def image(action, states):
    result = 0
    while states:
        low = states & -states
        states ^= low
        result |= 1 << action[low.bit_length() - 1]
    return result


def distances(clock, gate):
    n = len(clock)
    full = (1 << n) - 1
    assert all(
        reachability(clock, gate, 1 << state) == full for state in range(n)
    )
    queue = deque([(full, "")])
    seen = {full}
    avoiding = None
    reset = None
    while queue:
        states, word = queue.popleft()
        if states & 1 == 0 and avoiding is None:
            avoiding = word
        if states.bit_count() == 1 and reset is None:
            reset = word
        if avoiding is not None and reset is not None:
            break
        for name, row in zip("ab", (clock, gate)):
            after = image(row, states)
            if after not in seen:
                seen.add(after)
                queue.append((after, word + name))
    return avoiding, reset


def reachability(clock, gate, start):
    seen = start
    while True:
        expanded = seen | image(clock, seen) | image(gate, seen)
        if expanded == seen:
            return seen
        seen = expanded


def replay(path):
    closest = (-100, 0, 0)
    largest = (0, 0)
    count = 0
    for line in path.read_text().splitlines():
        length, tails, expected, p, s, t, *rest = line.split()
        length, tails, expected, p, s, t = map(int, (length, tails, expected, p, s, t))
        assert len({0, p, s, t}) == 4
        destinations = tuple(map(int, rest[:-1]))
        tape = tuple(map(int, rest[-1]))
        clock, gate = graph(length, tails, (0, p, s, t), destinations, tape)
        avoiding, reset = distances(clock, gate)
        assert avoiding is not None and reset is not None and len(avoiding) == expected
        n = len(clock)
        closest = max(closest, (expected - 2 * n + 2, n, expected))
        largest = max(largest, (expected, n))
        count += 1
    print(path.name, count, largest, closest)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    for name in ("results.txt", "tail-counts-results.txt", "stretch-results.txt",
                 "exhaustive-results.txt"):
        replay(here / name)
