from collections import deque
from itertools import combinations


def avoidance_distance(rows, target):
    """Breadth-first traversal of reverse images."""
    masks = []
    for row in rows:
        inverse = [0] * len(row)
        for source, destination in enumerate(row):
            inverse[destination] |= 1 << source
        masks.append(inverse)
    start = sum(1 << state for state in target)
    queue = deque([(start, 0)])
    seen = {start}
    while queue:
        current, depth = queue.popleft()
        if current == 0:
            return depth
        for inverse in masks:
            remaining = current
            predecessor = 0
            while remaining:
                low = remaining & -remaining
                remaining ^= low
                predecessor |= inverse[low.bit_length() - 1]
            if predecessor not in seen:
                seen.add(predecessor)
                queue.append((predecessor, depth + 1))
    return None


def collapse(n, target, representative):
    return tuple(representative if state in target else state for state in range(n))


def cerny(n):
    return tuple(range(1, n)) + (0,), tuple(range(n - 1)) + (0,)


def make_extension(rows, letter, target, destination):
    q = len(rows[0])
    split = tuple(q if state in target else letter[state] for state in range(q))
    return tuple(row + (q,) for row in rows) + (split + (destination,),)


def images(rows, start):
    visited = {start}
    queue = deque([(start, 0)])
    while queue:
        current, depth = queue.popleft()
        yield current, depth
        for row in rows:
            image = frozenset(row[state] for state in current)
            if image not in visited:
                visited.add(image)
                queue.append((image, depth + 1))


def verify_records(path, collapse_mode):
    count = 0
    best = (-100, 0, 0)
    for line in path.read_text().splitlines():
        size, letters, distance, mask, representative, *encoded = line.split()
        size, letters, distance, mask, representative = map(
            int, (size, letters, distance, mask, representative)
        )
        assert len(encoded) == letters
        rows = tuple(tuple(ord(char) - ord("a") for char in row) for row in encoded)
        assert all(len(row) == size and all(0 <= state < size for state in row)
                   for row in rows)
        target = frozenset(state for state in range(size) if mask & (1 << state))
        if "twocomplement" in path.name:
            assert len(target) == size - 2
        if path.name.startswith("perm-"):
            points = frozenset(range(size))
            assert all(frozenset(row) == points for row in rows)
            assert all(len(tuple(images((row,), frozenset((0,))))) < size
                       for row in rows)
            assert len(tuple(images(rows, frozenset((0,))))) == size
        if collapse_mode:
            designated = collapse(size, target, representative)
            rows = (*rows, designated)
        else:
            designated = rows[0]
            assert target == frozenset(state for state, dest in enumerate(designated)
                                       if dest == representative)
        extension = make_extension(rows, designated, target, representative)
        q = size
        full = frozenset(range(size + 1))
        for state in full:
            reachable = frozenset(next(iter(image))
                                  for image, _ in images(extension, frozenset((state,))))
            assert reachable == full
        avoiding = None
        synchronized = False
        for image, depth in images(extension, full):
            if q not in image and avoiding is None:
                avoiding = depth
            if len(image) == 1:
                synchronized = True
            if synchronized and avoiding is not None:
                break
        assert synchronized and avoiding == distance + 1
        assert avoidance_distance(rows, target) == distance
        count += 1
        best = max(best, (avoiding - 2 * size, size + 1, avoiding))
    print(path.name, count, best)


def cerny_pairs():
    for n in range(3, 19):
        rows = cerny(n)
        collapsed_scores = [
            avoidance_distance((*rows, collapse(n, pair, state)), pair)
            for pair in combinations(range(n), 2)
            for state in pair
        ]
        raw_scores = [avoidance_distance(rows, pair)
                      for pair in combinations(range(n), 2)]
        assert max(collapsed_scores) == n + 2
        assert max(raw_scores) == 2 * n
    print("Černý pairs: all 16 sizes matched")


def nonsynchronizing_base():
    size = 6
    target = frozenset((0, 2))
    turn = tuple(range(1, size)) + (0,)
    designated = collapse(size, target, 0)
    base = (turn, designated)
    extension = make_extension(base, designated, target, 0)
    minimum_rank = min(len(image) for image, _ in images(base, frozenset(range(size))))
    reset_distance = next(depth for image, depth in images(
        extension, frozenset(range(size + 1))) if len(image) == 1)
    assert minimum_rank == 2 and reset_distance == 19
    assert avoidance_distance(base, target) == 8
    assert avoidance_distance(extension, (size,)) == 9
    print("Nonsynchronizing base: rank 2, base avoidance 8, extension avoidance 9, reset 19")


def binary_tight_example():
    encoded = ("fdbcdbg", "aagggfe")
    rows = tuple(tuple(ord(char) - ord("a") for char in row) for row in encoded)
    full = frozenset(range(7))
    assert [len(set(row)) for row in rows] == [5, 4]
    for initial in full:
        assert sum(1 for _ in images(rows, frozenset((initial,)))) == 7
    for row, expected_count in zip(rows, (2, 3)):
        cycles = set()
        for state in full:
            path = []
            while state not in path:
                path.append(state)
                state = row[state]
            cycles.add(frozenset(path[path.index(state):]))
        assert len(cycles) == expected_count
    for first, second in combinations(full, 2):
        classes = [set((state,)) for state in full]

        def join(a, b):
            left = next(block for block in classes if a in block)
            right = next(block for block in classes if b in block)
            if left is right:
                return False
            left.update(right)
            classes.remove(right)
            return True

        join(first, second)
        changed = True
        while changed:
            changed = False
            for block in list(classes):
                for a, b in combinations(block, 2):
                    for row in rows:
                        changed = join(row[a], row[b]) or changed
        assert len(classes) == 1
    assert avoidance_distance(rows, (6,)) == 12
    reset_distance = next(depth for image, depth in images(rows, full) if len(image) == 1)
    assert reset_distance == 17
    avoiding = "aabaaaabaaab"
    reached = full
    for letter in avoiding:
        reached = frozenset(rows[ord(letter) - ord("a")][state] for state in reached)
    assert reached == frozenset((0, 4))
    print("Binary tight example: primitive, cycle counts 2 and 3, avoidance 12, reset 17")


if __name__ == "__main__":
    from pathlib import Path

    here = Path(__file__).resolve().parent
    cerny_pairs()
    nonsynchronizing_base()
    binary_tight_example()
    for filename in ("results.txt", "fiber-results.txt", "twocomplement-results.txt",
                     "perm-twocomplement-results.txt"):
        verify_records(here / filename, filename != "fiber-results.txt")
