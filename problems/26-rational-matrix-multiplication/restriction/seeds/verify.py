"""Verify all rectangular seed fixtures exactly in trace convention."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def verify(path):
    shape, count, *_ = path.stem.split('-')
    n, m, p = map(int, shape.split('x'))
    terms = json.loads(path.read_text())
    assert len(terms) == int(count[1:])
    actual = defaultdict(Fraction)
    for term in terms:
        assert tuple(map(len, term)) == (n * m, m * p, p * n)
        sparse = [
            [(i, value) for i, x in enumerate(factor) if (value := Fraction(x))]
            for factor in term
        ]
        assert all(sparse)
        for (a, u), (b, v), (c, w) in product(*sparse):
            actual[a, b, c] += u * v * w
    expected = {
        (i * m + j, j * p + k, k * n + i): 1
        for i, j, k in product(range(n), range(m), range(p))
    }
    assert {k: v for k, v in actual.items() if v} == expected
    print(f'{path.name}: verified {len(terms)} terms over Q')


if __name__ == '__main__':
    for path in sorted(Path(__file__).resolve().parent.glob('4x4x*-r*.json')):
        verify(path)
