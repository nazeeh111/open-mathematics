from collections import deque
from pathlib import Path


def reconstruct(rows):
    anchors = []
    n = 1
    for row in rows:
        anchors.append(n)
        n += len(row)
    tips = (0, *anchors)
    clock = [0]
    gate = [anchors[0]]
    for anchor, row in zip(anchors, rows):
        clock.extend(anchor + (phase + 1) % len(row) for phase in range(len(row)))
        gate.extend(tips[output] for output in row)
    return tuple(clock), tuple(gate)


def path_to(rows, target):
    n = len(rows[0])
    full = (1 << n) - 1
    queue = deque([(full, 0)])
    seen = {full}
    first_avoidance = None
    first_reset = None
    while queue:
        image, distance = queue.popleft()
        if first_avoidance is None and (image & (1 << target)) == 0:
            first_avoidance = distance
        if first_reset is None and image.bit_count() == 1:
            first_reset = distance
        if first_avoidance is not None and first_reset is not None:
            return first_avoidance, first_reset
        for row in rows:
            result = 0
            remaining = image
            while remaining:
                low = remaining & -remaining
                remaining ^= low
                result |= 1 << row[low.bit_length() - 1]
            if result not in seen:
                seen.add(result)
                queue.append((result, distance + 1))
    return first_avoidance, first_reset


def check_connected(rows):
    n = len(rows[0])
    for initial in range(n):
        queue = deque([initial])
        seen = {initial}
        while queue:
            state = queue.popleft()
            for row in rows:
                destination = row[state]
                if destination not in seen:
                    seen.add(destination)
                    queue.append(destination)
        assert len(seen) == n


def entries(path):
    for line in path.read_text().splitlines():
        n, avoidance, *table = line.split()
        rows = tuple(tuple(map(int, row)) for row in table)
        assert all(row and max(row) <= len(rows) for row in rows)
        assert int(n) == 1 + sum(map(len, rows))
        yield int(n), int(avoidance), rows


def replay(path):
    records = 0
    max_length = (0, 0)
    best_gap = (-10**6, 0, 0)
    extrema = {}
    for n, avoidance, rows in entries(path):
        graph = reconstruct(rows)
        check_connected(graph)
        measured, reset = path_to(graph, 0)
        assert measured == avoidance and reset is not None
        max_length = max(max_length, (avoidance, n))
        best_gap = max(best_gap, (avoidance - 2 * n + 2, n, avoidance))
        records += 1
        periods = tuple(map(len, rows))
        extrema[periods] = max(extrema.get(periods, 0), avoidance)
    print(path.name, records, max_length, best_gap)
    print("  " + " ".join(f"{'/'.join(map(str, p))}:{a}" for p, a in extrema.items()))


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    for name in ("results.txt", "long-anchor-results.txt", "exhaustive-results.txt"):
        replay(here / name)
