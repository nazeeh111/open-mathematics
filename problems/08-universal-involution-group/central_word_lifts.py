"""Export simple marking commutators proved central by ordinary tree rules."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
import re
import sys

from fixed_word_lifts import words
from tree_reduction import Terms


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--fixed", type=Path)
    parser.add_argument("--weight", type=int, default=10)
    parser.add_argument("--class-six-guard", action="store_true")
    args = parser.parse_args()
    terms = Terms(admissible_guards=True, class_six_guard=args.class_six_guard)

    @cache
    def value(word):
        return word[0] if len(word) == 1 else terms.bracket(value(word[:-1]), word[-1])

    candidates = sorted(words(args.weight), key=lambda w: (len(w), w))
    known_fixed = []
    if args.fixed:
        known_fixed = [tuple(map(int, re.findall("[1-4]", word)))
                       for word in re.findall(r"\[([1-4, ]+)\]", args.fixed.read_text())]
    central = []
    for word in candidates:
        node = value(word)
        if node and all(terms.commutes(node, mark) for mark in range(1, 5)):
            central.append(word)

    extra = [word for word in known_fixed if value(word) and terms.commutes(value(word), 4)]
    print("Direct central words by weight:", sorted(Counter(map(len, central)).items()),
          file=sys.stderr)
    print("Previously certified fixed words:", len(known_fixed),
          "with fourth commutation now certified:", len(extra), file=sys.stderr)
    result = sorted(set(central + extra))
    print("Union:", len(result), "digest:",
          sha256("".join("".join(map(str, w))+"\n" for w in result).encode()).hexdigest(),
          file=sys.stderr)
    print(f"CLDirectWords := {[list(w) for w in sorted(central)]};;")
    print(f"CLWords := {[list(w) for w in result]};;")


if __name__ == "__main__":
    main()
