#!/usr/bin/env python3
from collections import deque
from fractions import Fraction
from itertools import combinations


def letters_from(rows):
    return tuple(tuple(ord(c) - ord("a") for c in row) for row in rows.split())


def weight(subset, masses):
    return sum(masses[i] for i in subset)


def reverse_path(letters, target, masses=None):
    start = frozenset({target})
    queue = deque([(start, "")])
    visited = {start}
    while queue:
        subset, word = queue.popleft()
        if not subset:
            return word
        for index, letter in enumerate(letters):
            predecessor = frozenset(i for i, dest in enumerate(letter) if dest in subset)
            if predecessor in visited:
                continue
            if masses is not None and weight(predecessor, masses) > weight(subset, masses):
                continue
            visited.add(predecessor)
            queue.append((predecessor, chr(ord("a") + index) + word))
    return None


def forward_distances(letters, start):
    start = frozenset(start)
    distance = {start: 0}
    queue = deque([start])
    while queue:
        subset = queue.popleft()
        for letter in letters:
            image = frozenset(letter[i] for i in subset)
            if image not in distance:
                distance[image] = distance[subset] + 1
                queue.append(image)
    return distance


def stationary(letters, odds):
    n = len(letters[0])
    assert len(letters) == len(odds) and min(odds) > 0
    matrix = [
        [Fraction(sum(k for a, k in zip(letters, odds) if a[i] == j)
                  - (sum(odds) if i == j else 0)) for i in range(n)] + [Fraction(0)]
        for j in range(n - 1)
    ]
    matrix.append([Fraction(1)] * (n + 1))
    for col in range(n):
        pivot = next(row for row in range(col, n) if matrix[row][col])
        matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
        divisor = matrix[col][col]
        matrix[col] = [x / divisor for x in matrix[col]]
        for row in range(n):
            if row == col:
                continue
            multiplier = matrix[row][col]
            matrix[row] = [x - multiplier * y for x, y in zip(matrix[row], matrix[col])]
    return tuple(row[-1] for row in matrix)


def check(rows, target, odds):
    letters = letters_from(rows)
    n = len(letters[0])
    states = range(n)
    assert all(len(forward_distances(letters, [i])) == n for i in states)
    forward = forward_distances(letters, states)
    assert any(len(image) == 1 for image in forward)
    distance = min(d for image, d in forward.items() if target not in image)
    masses = stationary(letters, odds)
    assert sum(masses) == 1 and min(masses) > 0
    for j in states:
        assert sum(k * masses[i] for a, k in zip(letters, odds)
                   for i in states if a[i] == j) == sum(odds) * masses[j]
    monotone = reverse_path(letters, target, masses)
    assert monotone is not None
    assert distance == len(reverse_path(letters, target))
    sublevel = sum(weight(subset, masses) <= masses[target]
                   for k in range(1, n + 1) for subset in combinations(states, k))
    assert len(monotone) <= sublevel
    print(rows, target, odds, "masses", ",".join(map(str, masses)), "distance",
          distance, "monotone", len(monotone), monotone, "sublevel", sublevel)
    return distance, len(monotone), sublevel


if __name__ == "__main__":
    assert check("baaed acdeb", 0, (1, 1)) == (8, 8, 12)
    assert check("facdcaa acdefgb", 0, (1, 1)) == (12, 12, 44)
    assert check("deeacb fdabac", 0, (1, 3)) == (3, 4, 6)
    for n in range(3, 9):
        a = tuple((i - 1) % n for i in range(n))
        b = tuple(0 if i == 1 else i for i in range(n))
        rows = " ".join("".join(chr(ord("a") + i) for i in letter) for letter in (a, b))
        assert check(rows, 2, (1, 1)) == (n, n, n)
