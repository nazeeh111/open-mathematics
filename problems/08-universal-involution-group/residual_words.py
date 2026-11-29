"""Count weight-14 commutators that survive verified rank-three identities."""

from collections import Counter, defaultdict
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import product
from pathlib import Path
import runpy
import sys
from unittest.mock import patch


WEIGHT = 14
IDENTITY = (0, 0, 0, 0, 0)


def load_rank_three_model():
    path = Path(__file__).with_name("lower_bound.py")
    with patch.object(sys, "argv", [str(path), "--pairs"]), redirect_stdout(StringIO()):
        model = runpy.run_path(str(path))
    if not model["pair_mode"] or model["group_order_exponent"](3) != 11:
        raise RuntimeError("Expected the admissible rank-three model of order 2^11")
    return model["unit_product"]


def commutator_value(word, multiply):
    element = (1 << word[0], 0, 0, 0, 0)
    for letter in word[1:]:
        generator = (1 << letter, 0, 0, 0, 0)
        pair = multiply(element, generator)
        element = multiply(pair, pair)
    return element


def canonical(word):
    labels = {}
    return tuple(labels.setdefault(letter, len(labels)) for letter in word)


def adjacent_distinct(word):
    return all(a != b for a, b in zip(word, word[1:]))


def rank_three_relations(multiply):
    prefixes = set()
    for length in range(2, 7):
        for word in product(range(3), repeat=length):
            if canonical(word) != word or not adjacent_distinct(word):
                continue
            if commutator_value(word, multiply) != IDENTITY:
                continue
            prefixes.add(word)

    # The alternating four-letter block starts with an arbitrary square-one
    # prefix value, marked by 0 independently of the two block letters.
    assert commutator_value((0, 1, 2, 1, 2), multiply) == IDENTITY
    assert commutator_value((0, 1, 2, 1), multiply) != IDENTITY
    assert all(word in prefixes for word in product(range(3), repeat=6)
               if canonical(word) == word and adjacent_distinct(word))
    return prefixes


def equal_weight_four_prefixes(multiply):
    classes = defaultdict(list)
    for word in product(range(4), repeat=4):
        support = tuple(sorted(set(word)))
        if len(support) != 3 or not adjacent_distinct(word):
            continue
        encoded = tuple(support.index(letter) for letter in word)
        value = commutator_value(encoded, multiply)
        if value != IDENTITY:
            classes[support, value].append(word)
    return {word: group for group in classes.values() for word in group}


def canonical_words(weight, prefix=(0, 1), largest=1):
    if len(prefix) == weight:
        yield prefix
        return
    for letter in range(min(3, largest + 1) + 1):
        if letter != prefix[-1]:
            yield from canonical_words(weight, prefix + (letter,), max(largest, letter))


def first_pair_representative(word):
    # Swapping the first two involutions leaves their commutator unchanged.
    swapped = canonical((word[1], word[0]) + word[2:])
    return word <= swapped


def surviving_words(weight, prefixes, equal_prefixes, counts):
    for word in canonical_words(weight):
        counts["canonical, no adjacent repeats"] += 1
        if not first_pair_representative(word):
            continue
        counts["first-pair symmetry"] += 1
        if len(set(word)) < 4:
            continue
        counts["full support"] += 1
        if any(word[:length] in prefixes for length in range(2, 7)):
            continue
        counts["rank-three prefix"] += 1
        if any(word[i] == word[i + 2] and word[i + 1] == word[i + 3]
               for i in range(1, weight - 3)):
            continue
        counts["rank-three internal block"] += 1
        if any(canonical(prefix + word[4:]) < word
               for prefix in equal_prefixes.get(word[:4], ())):
            continue
        counts["equal weight-four prefixes"] += 1
        yield word


def main():
    multiply = load_rank_three_model()
    prefixes = rank_three_relations(multiply)
    equal_prefixes = equal_weight_four_prefixes(multiply)
    counts = Counter()
    digest = sha256()
    for word in surviving_words(WEIGHT, prefixes, equal_prefixes, counts):
        digest.update("".join(map(str, word)).encode("ascii") + b"\n")
    for stage, count in counts.items():
        print(f"{stage}: {count}")
    print(f"SHA-256 of digit words, one per line: {digest.hexdigest()}")
    print("Surviving words have not been proved trivial.")


if __name__ == "__main__":
    main()
