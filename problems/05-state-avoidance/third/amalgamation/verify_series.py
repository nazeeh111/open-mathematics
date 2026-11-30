from itertools import combinations
from pathlib import Path

from probe import avoidance_distance, images, make_extension


def decoded(row):
    return tuple(ord(char) - ord("a") for char in row)


def states_in(mask, size):
    return frozenset(state for state in range(size) if mask & (1 << state))


def direct_check(rows, target, distance):
    size = len(rows[0])
    full = frozenset(range(size))
    for state in full:
        assert sum(1 for _ in images(rows, frozenset((state,)))) == size
    measured = None
    synchronized = False
    for image, depth in images(rows, full):
        if measured is None and image.isdisjoint(target):
            measured = depth
        if len(image) == 1:
            synchronized = True
        if measured is not None and synchronized:
            break
    assert synchronized and measured == distance


def verify_series(path, keep):
    largest = (0, 0)
    closest = (-10**6, 0, 0)
    count = 0
    for line in path.read_text().splitlines():
        original_distance, residual, size, alphabet, distance, target, p, *rows = line.split()
        original_distance, residual, size, alphabet, distance, target, p = map(
            int, (original_distance, residual, size, alphabet, distance, target, p)
        )
        rows = tuple(map(decoded, rows))
        assert len(rows) == alphabet
        chosen = states_in(target, size)
        assert p not in chosen and rows[0][p] == p
        assert all(rows[0][state] == p for state in chosen)
        assert avoidance_distance(rows, chosen) == original_distance
        first = make_extension(rows, rows[0], chosen, p)
        if not keep:
            first = first[1:]
        assert avoidance_distance(first, (size,)) == original_distance + 1
        full_residual = frozenset(state for state, out in enumerate(first[-1]) if out == p)
        assert full_residual == states_in(residual, size + 1)
        direct_check(first, full_residual, distance)
        second = make_extension(first, first[-1], full_residual, p)
        direct_check(second, frozenset((size + 1,)), distance + 1)
        largest = max(largest, (distance + 1, size + 2))
        closest = max(closest, (distance - 2 * size - 1, size + 2, distance + 1))
        count += 1
    print(path.name, count, largest, closest)


def verify_splits(path):
    records = 0
    best = None
    for line in path.read_text().splitlines():
        if line.startswith("trials "):
            _, trials, _, excess = line.split()
            break
        size, alphabet, distance, target, state, *rows = line.split()
        size, alphabet, distance, target, state = map(
            int, (size, alphabet, distance, target, state)
        )
        rows = tuple(map(decoded, rows))
        assert len(rows) == alphabet and target == 1 << state
        direct_check(rows, frozenset((state,)), distance)
        records += 1
        best = distance
    print(path.name, records, trials, excess, best)


def series_seeds(path, keep):
    for line in path.read_text().splitlines():
        _, residual, size, _, _, target, p, *encoded = line.split()
        residual, size, target, p = map(int, (residual, size, target, p))
        rows = tuple(map(decoded, encoded))
        first = make_extension(rows, rows[0], states_in(target, size), p)
        if not keep:
            first = first[1:]
        remaining = states_in(residual, size + 1)
        if 3 <= len(remaining) <= 5:
            yield first, remaining, p


def additional_stages(here):
    visited = set()
    summary = {}

    def visit(rows, remaining, p, stage):
        node = rows, remaining, p, stage
        if node in visited:
            return
        visited.add(node)
        n = len(rows[0])
        q = n - 1
        if stage >= 4:
            return

        others = sorted(remaining - {q})
        for width in range(len(others) + 1):
            for chosen in combinations(others, width):
                target = frozenset((q, *chosen))
                distance = avoidance_distance(rows, target) + 1
                count, largest, closest = summary.get(stage + 1, (0, 0, -10**6))
                summary[stage + 1] = (count + 1, max(largest, distance),
                                      max(closest, distance - 2 * n))
                if distance > 2 * n:
                    raise AssertionError((rows, target, distance))
                if width == 0 or width == len(others):
                    continue
                new_rows = make_extension(rows, rows[-1], target, p)
                new_remaining = frozenset(state for state, destination in enumerate(new_rows[-1])
                                          if destination == p)
                visit(new_rows, new_remaining, p, stage + 1)

    for mode in ("keep", "drop"):
        for rows, remaining, p in series_seeds(here / f"series-{mode}-results.txt", mode == "keep"):
            visit(rows, remaining, p, 1)
    for stage, (count, largest, closest) in sorted(summary.items()):
        print("additional-stage", stage, count, largest, closest)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    verify_splits(here / "binary-split-results.txt")
    for mode in ("keep", "drop"):
        verify_series(here / f"series-{mode}-results.txt", mode == "keep")
    additional_stages(here)
