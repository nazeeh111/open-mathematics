"""Test the balanced degree-eight projection of the class-seven ideal."""

from contextlib import redirect_stdout
from io import StringIO
from itertools import product
from pathlib import Path
from runpy import run_path
import sys
from unittest.mock import patch


def main():
    path = Path(__file__).with_name("prefix_bound.py")
    with patch.object(sys, "argv", [str(path)]), redirect_stdout(StringIO()):
        model = run_path(str(path))
    multiply = model["multiply"]
    put = model["put"]
    # Retain a single marked letter, 0, and aggregate the other three letters.
    balanced_words = [w for w in product(range(4), repeat=8)
                      if w.count(0) == 4 and all(a != b for a, b in zip(w, w[1:]))]
    multiply.__globals__["index"][8] = {word: i for i, word in enumerate(balanced_words)}

    closure = {}
    for relation in model["refined"].values():
        for letter in (1, 2, 4, 8):
            put(closure, multiply(relation, 7, letter, 1))
            put(closure, multiply(letter, 1, relation, 7))

    print("Balanced degree-eight words:", len(balanced_words))
    print("Rank of projected inherited ideal:", len(closure))
    print("Dimension remaining in projected quotient:", len(balanced_words) - len(closure))


if __name__ == "__main__":
    main()
