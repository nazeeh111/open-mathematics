"""Exhaustively check which coding offsets a length-10 factor can occupy."""

from collections import defaultdict
from itertools import pairwise

SOURCE = ("01", "23", "4", "21", "0")
CODINGS = (
    ("0000", "1011", "0011", "1101", "10"),
    ("0000", "1101", "1100", "01", "1011"),
)


def apply(word, morphism):
    return "".join(morphism[int(letter)] for letter in word)


def source_pairs():
    pairs = {x + y for image in SOURCE for x, y in pairwise(image)}
    while True:
        after = pairs | {SOURCE[int(x)][-1] + SOURCE[int(y)][0] for x, y in pairs}
        if pairs == after:
            return pairs
        pairs = after


def cover(coding, length):
    words = sorted(source_pairs())
    blocks = list("01234")
    while min(len(apply(u, coding)) for u in blocks) < length - 1:
        blocks = [apply(u, blocks) for u in SOURCE]
    for pair in words:
        source_word = apply(pair, blocks)
        binary_word = apply(source_word, coding)
        offsets = [
            (i, len(coding[int(letter)]) - i - 1)
            for letter in source_word
            for i in range(len(coding[int(letter)]))
        ]
        yield binary_word, offsets


def summarize(coding, length):
    parity = defaultdict(set)
    left = defaultdict(set)
    right = defaultdict(set)
    for word, offsets in cover(coding, length):
        for i in range(len(word) - length + 1):
            factor = word[i:i + length]
            parity[factor].add(i % 2)
            left[factor].add(offsets[i][0])
            right[factor].add(offsets[i + length - 1][1])
    return (
        sorted(word for word, choices in parity.items() if len(choices) > 1),
        sum(len(choices) > 1 for choices in left.values()),
        sum(len(choices) > 1 for choices in right.values()),
    )


if __name__ == "__main__":
    for i, coding in enumerate(CODINGS, 1):
        for length in (9, 10):
            ambiguous, left, right = summarize(coding, length)
            print(f"{i=} {length=} {ambiguous=} {left=} {right=}")
