"""Verify ordinary pair commutation among the 33 independent fixed lifts."""

import argparse
from functools import cache
from itertools import combinations
from pathlib import Path
import re

from tree_reduction import Terms


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lift_output", type=Path)
    parser.add_argument("--commuting-replacement", action="store_true")
    args = parser.parse_args()
    words = [
        tuple(int(x) for x in raw.split(","))
        for raw in re.findall(r'"ordinary local calculus",\s*\[([1-4,\s]+)\]',
                              args.lift_output.read_text())
    ]
    assert len(words) == 33
    terms = Terms(admissible_guards=True)
    if args.commuting_replacement:
        terms.splits.append(())  # Mark 5 is square-one and commutes with mark 4.
        terms.known[(4, 5)] = 0

    @cache
    def value(word):
        return word[0] if len(word) == 1 else terms.bracket(value(word[:-1]), word[-1])

    values = list(map(value, words))
    assert 0 not in values and len(set(values)) == len(values)
    pairs = list(combinations(values, 2))
    assert all(terms.commutes(a, b) for a, b in pairs)
    print("Ordinarily certified commuting pairs:", len(pairs))
    if args.commuting_replacement:
        replacements = [value(tuple(5 if x == 4 else x for x in word)) for word in words]
        assert all(terms.commutes(a, b) for a in values for b in replacements)
        print("Ordinarily certified mixed pairs:", len(values) * len(replacements))
    print("Independent words in acquisition order:")
    print(*("".join(map(str, word)) for word in words), sep="\n")


if __name__ == "__main__":
    main()
