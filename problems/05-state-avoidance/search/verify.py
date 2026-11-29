#!/usr/bin/env python3
"""Independently verify reported mutation-search witnesses with preimage BFS."""

from collections import deque
from pathlib import Path
import sys


def shortest_avoiding(letters, target):
    """Prepending a letter replaces a target set by its inverse image."""
    start = frozenset((target,))
    queue = deque([(start, "")])
    seen = {start}
    while queue:
        states, word = queue.popleft()
        if not states:
            return word
        for index, letter in enumerate(letters):
            previous = frozenset(q for q, dest in enumerate(letter) if dest in states)
            if previous not in seen:
                seen.add(previous)
                queue.append((previous, chr(ord("a") + index) + word))
    return None


def shortest_reset(letters):
    initial = frozenset(range(len(letters[0])))
    queue = deque([(initial, "")])
    seen = {initial}
    while queue:
        states, word = queue.popleft()
        if len(states) == 1:
            return word
        for index, letter in enumerate(letters):
            image = frozenset(letter[q] for q in states)
            if image not in seen:
                seen.add(image)
                queue.append((image, word + chr(ord("a") + index)))
    return None


def reachable(letters, start):
    seen = {start}
    agenda = [start]
    for q in agenda:
        for letter in letters:
            dest = letter[q]
            if dest not in seen:
                seen.add(dest)
                agenda.append(dest)
    return seen


def essential_letters(letters):
    """A letter is essential if deleting it breaks either DFA hypothesis."""
    n = len(letters[0])
    count = 0
    for index in range(len(letters)):
        remaining = letters[:index] + letters[index + 1:]
        if (any(len(reachable(remaining, q)) < n for q in range(n))
                or shortest_reset(remaining) is None):
            count += 1
    return count


def image_of(letters, word):
    states = set(range(len(letters[0])))
    for letter in word:
        states = {letters[ord(letter) - ord("a")][q] for q in states}
    return states


def verify(path):
    for line in path.read_text().splitlines():
        if not line.startswith("witness "):
            continue
        _, size, phase, state, length, *transitions = line.split()
        n, target, distance = map(int, (size, state, length))
        letters = [tuple(ord(q) - ord("a") for q in letter) for letter in transitions]
        assert len(letters) == len(set(letters))
        assert all(len(letter) == n and all(0 <= q < n for q in letter) for letter in letters)
        assert all(len(reachable(letters, q)) == n for q in range(n))
        reset = shortest_reset(letters)
        assert reset is not None and len(image_of(letters, reset)) == 1
        words = [shortest_avoiding(letters, q) for q in range(n)]
        assert all(word is not None for word in words)
        assert all(q not in image_of(letters, word) for q, word in enumerate(words))
        actual = len(words[target])
        assert actual == max(map(len, words)) or phase == "above-bound"
        if phase == "above-bound":
            assert actual >= distance == 2 * n - 1
        else:
            assert actual == distance
        essential = essential_letters(letters)
        if phase.endswith("-essential"):
            assert essential == len(letters)
        print(n, phase, len(letters), essential,
              target, actual, words[target], reset)


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
