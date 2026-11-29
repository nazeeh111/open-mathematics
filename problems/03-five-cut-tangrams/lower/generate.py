"""Generate the finite four-letter obstruction and its direct cut witnesses."""

import itertools
import sys

def pair_blocks(word, remaining, budget):
    if not remaining:
        return ()
    if budget == 0:
        return None
    start = (remaining & -remaining).bit_length() - 1
    for other in range(start + 1, len(word)):
        for length in range(1, min(other - start, len(word) - other) + 1):
            end = length - 1
            if (
                not (remaining & (1 << (start + end)))
                or not (remaining & (1 << (other + end)))
                or word[start + end] != word[other + end]
            ):
                break
            mask = (1 << length) - 1
            unresolved = remaining ^ ((mask << start) | (mask << other))
            tail = pair_blocks(word, unresolved, budget - 1)
            if tail is not None:
                return ((start, other, length),) + tail
    return None

def find_suffix(word):
    parity = 0
    for start in range(len(word) - 1, -1, -1):
        parity ^= 1 << int(word[start])
        if parity == 0:
            suffix = word[start:]
            pairs = pair_blocks(suffix, (1 << len(suffix)) - 1, 5)
            if pairs is not None:
                return suffix, pairs
    return None

def normalize(word):
    mapping = {}
    for letter in word:
        if letter not in mapping:
            mapping[letter] = str(len(mapping))
    return "".join(mapping[letter] for letter in word)

def cuts(word, pairs):
    for assignment in itertools.product((0, 1), repeat=len(pairs)):
        labeled_intervals = []
        for (a, b, width), color in zip(pairs, assignment):
            labeled_intervals.extend(((a, a + width, color), (b, b + width, 1 - color)))
        labeled_intervals.sort()
        required = []
        optional = []
        for i, (first, second) in enumerate(zip(labeled_intervals, labeled_intervals[1:])):
            boundaries = required if first[2] != second[2] else optional
            boundaries.append(i)
        for extra_count in range(min(5 - len(required), len(optional)) + 1):
            for extra in itertools.combinations(optional, extra_count):
                boundaries = sorted(required + list(extra))
                ends = [labeled_intervals[i][1] for i in boundaries]
                sides = [[], []]
                for i, start in enumerate([0] + [part + 1 for part in boundaries]):
                    sides[labeled_intervals[start][2]].append(i)
                parts = [word[a:b] for a, b in zip([0] + ends, ends + [len(word)])]
                for left in itertools.permutations(sides[0]):
                    first = "".join(parts[i] for i in left)
                    for right in itertools.permutations(sides[1]):
                        if first == "".join(parts[i] for i in right):
                            return ends, left, right
    raise ValueError((word, pairs))

def main():
    level = [""]
    obstructions = {}
    for depth in range(1, 33):
        new_level = []
        for word in level:
            for letter in "0123"[:len(set(word)) + 1]:
                candidate = word + letter
                result = find_suffix(candidate)
                if result is None:
                    new_level.append(candidate)
                    continue
                suffix, pairs = result
                normalized = normalize(suffix)
                if normalized not in obstructions:
                    obstructions[normalized] = cuts(normalized, pairs)
        level = new_level
        print(depth, len(level), level[0] if level else "-", file=sys.stderr)
    if level:
        raise ValueError("unexpected survivor at depth 32")
    for word in sorted(obstructions, key=lambda word: (len(word), word)):
        fields = [",".join(map(str, field)) for field in obstructions[word]]
        print(word, *fields, sep="\t")


if __name__ == "__main__":
    main()
