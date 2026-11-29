#!/usr/bin/env python3
"""Replay portal witnesses with bounded bidirectional image search."""
from ast import literal_eval
from collections import deque
from pathlib import Path
from itertools import combinations
from gates import BASES
from portals import lifted_rows
from imperfect_clock import build, cycle_count


def bounded_avoider(rows, target, bound):
    n = len(rows[0])

    def paths(initial, horizon, step, add_letter):
        queue = deque([(initial, "")])
        seen = {initial}
        output = []
        while queue:
            states, word = queue.popleft()
            output.append((states, word))
            if len(word) == horizon:
                continue
            for letter, row in zip("ab", rows):
                image = step(states, row)
                if image not in seen:
                    seen.add(image)
                    queue.append((image, add_letter(word, letter)))
        return output

    cut = bound // 2
    prefixes = paths(frozenset(range(n)), cut,
                     lambda states, row: frozenset(row[x] for x in states),
                     lambda word, letter: word + letter)
    suffixes = paths(frozenset({target}), bound - cut,
                     lambda states, row: frozenset(x for x, y in enumerate(row) if y in states),
                     lambda word, letter: letter + word)
    # Index suffixes by preimage membership. The list is ordered by length.
    suffixes_with_state = [0] * n
    for index, (states, _) in enumerate(suffixes):
        marker = 1 << index
        for x in states:
            suffixes_with_state[x] |= marker
    all_suffixes = (1 << len(suffixes)) - 1
    best = None
    for states, prefix in prefixes:
        disjoint_suffixes = all_suffixes
        for x in states:
            disjoint_suffixes &= ~suffixes_with_state[x]
        if disjoint_suffixes:
            first = (disjoint_suffixes & -disjoint_suffixes).bit_length() - 1
            word = prefix + suffixes[first][1]
            if best is None or len(word) < len(best):
                best = word
    if best is None:
        raise ValueError("No avoiding word within bound")
    return best


def apply(rows, states, word):
    for letter in word:
        row = rows[ord(letter) - ord("a")]
        states = {row[x] for x in states}
    return states


def merge_pair(rows, pair):
    todo = deque([(pair, "")])
    seen = {pair}
    while todo:
        (x, y), prefix = todo.popleft()
        for index, row in enumerate(rows):
            a, b = row[x], row[y]
            word = prefix + chr(ord("a") + index)
            if a == b:
                return word
            image = tuple(sorted((a, b)))
            if image not in seen:
                seen.add(image)
                todo.append((image, word))
    raise ValueError("Impossible pair")


def check_hypotheses(rows):
    n = len(rows[0])
    for start in range(n):
        reached = {start}
        frontier = [start]
        for x in frontier:
            for row in rows:
                y = row[x]
                if y not in reached:
                    reached.add(y)
                    frontier.append(y)
        assert len(reached) == n
    # Greedily merge a pair in the current image and replay the whole word.
    full = set(range(n))
    states, reset = full, ""
    while len(states) > 1:
        pair = tuple(sorted(states)[:2])
        word = merge_pair(rows, pair)
        shrunk = apply(rows, states, word)
        assert len(shrunk) < len(states)
        states = shrunk
        reset += word
    assert len(apply(rows, full, reset)) == 1


def cyclic_target(row, target):
    x = row[target]
    for _ in row:
        if x == target:
            return True
        x = row[x]
    return False


def has_proper_quotient(rows):
    n = len(rows[0])
    # Each nonidentity congruence identifies at least one distinct pair.
    # Repeatedly close that pair under letters and equivalence.
    for x, y in combinations(range(n), 2):
        classes = list(range(n))
        pending = [(x, y)]
        for left, right in pending:
            if classes[left] == classes[right]:
                continue
            keep, merge = classes[left], classes[right]
            for state in range(n):
                if classes[state] == merge:
                    classes[state] = keep
                    pending.extend((row[left], row[state]) for row in rows)
        if len(set(classes)) > 1:
            return True
    return False


def main():
    location = Path(__file__).parent
    bases = {name: [tuple(ord(x) - ord("a") for x in row) for row in rows]
             for name, *rows in BASES}
    for filename, fields in (("portals.txt", 7), ("double-portals.txt", 8)):
        for line in (location / filename).read_text().splitlines():
            *meta, encoded = line.split(maxsplit=fields)
            name, k = meta[:2]
            distance = int(meta[-1])
            rows = lifted_rows(bases[name], int(k))
            if fields == 7:
                letter, source, destination, target = literal_eval(encoded)
                rows[letter][source] = destination
            else:
                first, second, target = literal_eval(encoded)
                rows[0][first[0]] = first[1]
                rows[1][second[0]] = second[1]
            word = bounded_avoider(rows, target, distance)
            assert len(word) == distance
            assert target not in apply(rows, set(range(len(rows[0]))), word)
            check_hypotheses(rows)
            print(filename, name, k, target, distance, word, flush=True)

    for line in (location / "imperfect-clock.txt").read_text().splitlines():
        name, k, _, _, _, _, _, distance, encoded, gain, encoded_gain = line.split(" | ")
        for label, data in (("maximum", encoded), ("gain", encoded_gain)):
            shifts, gates, edits, target, *comparison = literal_eval(data)
            rows = build(bases[name], shifts, gates, edits)
            exact = int(distance)
            if comparison:
                before, exact = comparison
                assert exact - before == int(gain)
                clean_rows = build(bases[name], shifts, gates, ())
                assert len(bounded_avoider(clean_rows, target, before)) == before
            word = bounded_avoider(rows, target, exact)
            assert len(word) == exact
            assert target not in apply(rows, set(range(len(rows[0]))), word)
            check_hypotheses(rows)
            ranks = tuple(len(set(row)) for row in rows)
            cycles = tuple(map(cycle_count, rows))
            assert min(ranks) >= 4 and min(cycles) >= 2
            both_needed = all(cyclic_target(row, target) for row in rows)
            if label == "maximum":
                assert both_needed
            print("imperfect-clock.txt", name, k, label, target, exact, word, ranks, cycles,
                  both_needed, has_proper_quotient(rows), flush=True)


if __name__ == "__main__":
    main()
