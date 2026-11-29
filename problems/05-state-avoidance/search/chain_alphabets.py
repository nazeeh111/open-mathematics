#!/usr/bin/env python3
"""Exhaust all alphabets in the common-chain transition class."""

import argparse
from collections import deque
from functools import cache
from itertools import product


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def cycle_contains(letter, target):
    state = target
    for _ in letter:
        state = letter[state]
        if state == target:
            return True
    return False


def maximal_cliques(neighbors):
    """Bron–Kerbosch with pivoting, represented by integer bit sets."""
    def visit(chosen, candidates, excluded):
        if not (candidates | excluded):
            yield chosen
            return
        pivot = max(indices(candidates | excluded),
                    key=lambda i: (candidates & neighbors[i]).bit_count())
        for index in indices(candidates & ~neighbors[pivot]):
            bit = 1 << index
            yield from visit(chosen | bit, candidates & neighbors[index],
                             excluded & neighbors[index])
            candidates ^= bit
            excluded |= bit

    yield from visit(0, (1 << len(neighbors)) - 1, 0)


def connected(letters, n):
    for reverse in (False, True):
        neighbors = [0] * n
        for letter in letters:
            for state, dest in enumerate(letter):
                if reverse:
                    neighbors[dest] |= 1 << state
                else:
                    neighbors[state] |= 1 << dest
        seen = 1
        pending = 1
        while pending:
            state = (pending & -pending).bit_length() - 1
            pending ^= 1 << state
            next_states = neighbors[state] & ~seen
            pending |= next_states
            seen |= next_states
        if seen.bit_count() != n:
            return False
    return True


def synchronizes(letters, n):
    unseen = 0
    preceding = [0] * (n * n)
    diagonals = 0
    for left in range(n):
        diagonals |= 1 << (left * n + left)
        for right in range(left + 1, n):
            pair = left * n + right
            unseen |= 1 << pair
            for letter in letters:
                low, high = sorted((letter[left], letter[right]))
                preceding[low * n + high] |= 1 << pair
    pending = diagonals
    while pending:
        pair = (pending & -pending).bit_length() - 1
        pending ^= 1 << pair
        newly_mergeable = preceding[pair] & unseen
        unseen ^= newly_mergeable
        pending |= newly_mergeable
    return unseen == 0


def search(n, target):
    limit = 2 * n - 2
    all_letters = [block[:3] + tuple(range(4, n)) + block[3:]
                   for block in product(range(4), repeat=4)]
    letters = [letter for letter in all_letters if cycle_contains(letter, target)]
    inverse = []
    for letter in letters:
        preimages = [0] * n
        for state, dest in enumerate(letter):
            preimages[dest] |= 1 << state
        inverse.append(preimages)

    @cache
    def preimage(index, states):
        return sum(inverse[index][state] for state in indices(states))

    @cache
    def short_avoidance_support(alphabet):
        """Return the set of letters of a shortest word of length <= limit."""
        allowed = tuple(indices(alphabet))
        initial = 1 << target
        queue = deque([(initial, 0, 0)])
        seen = {initial}
        while queue:
            states, support, depth = queue.popleft()
            if depth == limit:
                continue
            for index in allowed:
                previous = preimage(index, states)
                if previous == 0:
                    return support | (1 << index)
                if previous not in seen:
                    queue.append((previous, support | (1 << index), depth + 1))
                    seen.add(previous)
        return None

    neighbors = [0] * len(letters)
    for i in range(len(letters)):
        for j in range(i):
            if short_avoidance_support((1 << i) | (1 << j)) is None:
                neighbors[i] |= 1 << j
                neighbors[j] |= 1 << i

    seen = set()
    valid = 0
    counterexamples = []

    def check(alphabet, required):
        nonlocal valid
        key = (alphabet, required)
        if key in seen:
            return
        seen.add(key)
        if required.bit_count() >= 3 and short_avoidance_support(required) is not None:
            return
        if required.bit_count() >= 2:
            for index in indices(alphabet & ~required):
                bit = 1 << index
                if short_avoidance_support(required | bit) is not None:
                    alphabet ^= bit
        transitions = [letters[i] for i in indices(alphabet)]
        if not connected(transitions, n) or not synchronizes(transitions, n):
            return
        valid += 1
        support = short_avoidance_support(alphabet)
        if support is None:
            counterexamples.append(transitions)
            return
        for index in indices(support & ~required):
            bit = 1 << index
            check(alphabet ^ bit, required)
            required |= bit

    cliques = list(maximal_cliques(neighbors))
    movers = sum(1 << i for i, letter in enumerate(letters) if letter[target] != target)
    for clique in cliques:
        for index in indices(clique & movers):
            bit = 1 << index
            check(clique, bit)
            clique ^= bit

    print(n, target, len(letters), sum(mask.bit_count() for mask in neighbors) // 2,
          len(cliques), len(seen), valid, len(counterexamples), flush=True)
    for alphabet in counterexamples:
        rows = ["".join(chr(ord("a") + q) for q in letter) for letter in alphabet]
        print("witness", n, "above-bound", target, limit + 1, *rows, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    parser.add_argument("--target", type=int)
    options = parser.parse_args()
    if not 5 <= options.first <= options.last:
        parser.error("expected 5 <= first <= last")
    if options.target is not None and not 0 <= options.target < options.first:
        parser.error("target must exist at every requested size")
    for size in range(options.first, options.last + 1):
        targets = range(size) if options.target is None else (options.target,)
        for state in targets:
            search(size, state)
