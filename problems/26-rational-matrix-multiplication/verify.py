"""Check a row-major rational 4x4 bilinear algorithm, allowing zero terms."""
import argparse
import itertools
import json
from fractions import Fraction
from pathlib import Path


def rational(entry):
    if type(entry) not in (str, int):
        raise ValueError("Use integers or exact fraction strings.")
    return Fraction(entry)


def verify(path, max_terms):
    raw = json.loads(path.read_text())
    if not isinstance(raw, list) or len(raw) > max_terms:
        raise ValueError(f"Expected a list of at most {max_terms} terms.")
    tensor = [Fraction(0)] * 4096
    for term in raw:
        if len(term) != 3 or any(len(v) != 16 for v in term):
            raise ValueError("Each term needs three row-major vectors of length 16.")
        sparse = [[(j, x) for j, entry in enumerate(v) if (x := rational(entry))]
                  for v in term]
        for (i, x), (j, y), (k, z) in itertools.product(*sparse):
            tensor[256*i+16*j+k] += x*y*z
    for i, j, k in itertools.product(range(16), repeat=3):
        expected = int(i % 4 == j // 4 and k == 4*(i//4) + j%4)
        actual = tensor[256*i+16*j+k]
        if actual != expected:
            raise ValueError(f"Coefficient ({i}, {j}, {k}) is {actual}; expected {expected}.")
    print(f"{len(raw)} terms verified exactly at all 4096 coefficients.")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scheme', type=Path)
    parser.add_argument('--max-terms', type=int, default=47)
    args = parser.parse_args()
    verify(args.scheme, args.max_terms)
