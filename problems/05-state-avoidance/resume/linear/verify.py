"""Replay the rank-four example using exact arithmetic and subset BFS."""

from collections import deque
from fractions import Fraction

LETTERS = {
    "a": (4, 5, 5, 4, 6, 5, 0),
    "b": (3, 5, 0, 1, 6, 2, 4),
}
N = len(LETTERS["a"])
Q = frozenset(range(N))
TARGET = 4


def reachable(initial, letters=LETTERS):
    first = frozenset(initial)
    todo = deque([(first, "")])
    seen = {first}
    while todo:
        subset, word = todo.popleft()
        yield subset, word
        for name, letter in letters.items():
            image = frozenset(letter[state] for state in subset)
            if image not in seen:
                seen.add(image)
                todo.append((image, word + name))


def basis(rows):
    pivots = {}
    for row in rows:
        residual = [Fraction(value) for value in row]
        for pivot, normalized in sorted(pivots.items()):
            coefficient = residual[pivot]
            residual = [
                value - coefficient * other
                for value, other in zip(residual, normalized)
            ]
        pivot = next((i for i, value in enumerate(residual) if value), None)
        if pivot is not None:
            pivots[pivot] = tuple(value / residual[pivot] for value in residual)
    return tuple(pivots.values())


def reverse_dimensions(target, letters=LETTERS):
    rows = basis([(1,) * N, tuple(int(state == target) for state in range(N))])
    dimensions = [len(rows)]
    while True:
        pullbacks = [
            tuple(row[letter[state]] for state in range(N))
            for letter in letters.values()
            for row in rows
        ]
        expanded = basis([*rows, *pullbacks])
        dimensions.append(len(expanded))
        if len(rows) == len(expanded):
            return dimensions
        rows = expanded


def check_scope_control():
    letters = {
        "a": (0, 1, 2, 3, 4, 5, 0),
        "b": (1, 2, 3, 4, 5, 6, 0),
    }
    target = 1
    assert len(reverse_dimensions(target, letters)) - 1 == 6
    assert {state for state in Q if letters["b"][state] == target} == {0}
    assert letters["a"][target] == target
    assert letters["b"][target] != target

    paths = list(reachable(Q, letters))
    by_rank = {}
    for image, word in paths:
        by_rank.setdefault(len(image), len(word))
    assert by_rank == {7: 0, 6: 1, 5: 4, 4: 7, 3: 10, 2: 17, 1: 36}
    best_certificate = min(
        depth + (rank - 2) * 6 + 2 if rank >= 2 else depth + 1
        for rank, depth in by_rank.items()
    )
    assert best_certificate == 18
    assert next(word for image, word in paths if target not in image) == "abb"
    print("scope control length certificate:", best_certificate)
    print("scope control shortest avoiding word: abb")


def main():
    for state in Q:
        assert {next(iter(image)) for image, _ in reachable({state})} == Q
    alphabet_rank = min(len(set(letter)) for letter in LETTERS.values())
    assert alphabet_rank == 4

    paths = list(reachable(Q))
    pair_word = next(word for image, word in paths if len(image) <= 2)
    reset_word = next(word for image, word in paths if len(image) == 1)
    avoiding_word = next(word for image, word in paths if TARGET not in image)
    assert len(pair_word) == 11
    assert len(reset_word) == 16
    assert avoiding_word == "abbbba"
    assert {TARGET, LETTERS["b"][TARGET]} <= set(LETTERS["a"])
    assert LETTERS["b"][LETTERS["b"][TARGET]] == TARGET

    dimensions = reverse_dimensions(TARGET)
    phase_bound = len(dimensions) - 1
    moving_fibres = [
        {state for state in Q if letter[state] == TARGET}
        for letter in LETTERS.values()
        if letter[TARGET] != TARGET
    ]
    common_size = len(set.intersection(*moving_fibres))
    certificate = 1 + (alphabet_rank - 2) * phase_bound + common_size + 1
    assert common_size == 0
    assert certificate <= 2 * N - 2

    print("reverse dimensions through repeated dimension:", dimensions)
    print("avoid-or-compress bound:", phase_bound)
    print("length certificate:", certificate)
    print("shortest rank-two word:", pair_word)
    print("shortest reset word:", reset_word)
    print("shortest avoiding word:", avoiding_word)


if __name__ == "__main__":
    main()
    check_scope_control()
