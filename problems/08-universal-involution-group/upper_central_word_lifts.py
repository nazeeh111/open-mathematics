"""Find simple commutators lying in certified upper-central layers."""

from argparse import ArgumentParser
from functools import cache
from itertools import permutations
from pathlib import Path
import re
import sys

from fixed_word_lifts import words
from tree_reduction import Terms


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--central", type=Path)
    parser.add_argument("--class-six-guard", action="store_true")
    args = parser.parse_args()
    terms = Terms(admissible_guards=True, class_six_guard=args.class_six_guard)

    @cache
    def value(word):
        return word[0] if len(word) == 1 else terms.bracket(value(word[:-1]), word[-1])

    central = set()
    if args.central:
        source = args.central.read_text().split("CLWords := ", 1)[1]
        certificates = [tuple(map(int, re.findall("[1-4]", word)))
                        for word in re.findall(r"\[([1-4, ]+)\]", source)]
        central = {value(tuple(perm[i-1] for i in word))
                   for perm in permutations(range(1, 5)) for word in certificates}
        print("Relabeled central certificate nodes:", len(central), file=sys.stderr)

    @cache
    def upper(node, height):
        if node == 0 or node in central:
            return True
        if height == 1:
            return all(terms.commutes(node, mark) for mark in range(1, 5))
        return all(upper(terms.bracket(node, mark), height - 1) for mark in range(1, 5))

    print("UCLayers := [];;", flush=True)
    for weight in range(5, 11):
        candidates = sorted(word for word in words(weight) if len(word) == weight)
        proved = [word for word in candidates if value(word) and upper(value(word), 11-weight)]
        print(weight, len(candidates), len(proved), file=sys.stderr, flush=True)
        print(f"UCLayers[{weight}] := {[list(w) for w in proved]};;", flush=True)


if __name__ == "__main__":
    main()
