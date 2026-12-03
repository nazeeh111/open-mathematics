"""Build and run two independent seven-term enumerators; compare every support.

Run: python3 review_seven.py
Requires a C++17 compiler (CXX, default clang++). Build products stay in a
project-local temporary directory and are removed on completion.
"""
import hashlib
import json
import os
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path


def main():
    directory = Path(__file__).resolve().parent
    terms = json.loads((directory / 'baseline48.json').read_text())
    assert len(terms) == 48
    coordinates = []
    packed = []
    for term in terms:
        assert len(term) == 3
        for vector in term:
            assert len(vector) == 16
            residues = []
            for value in vector:
                rational = Fraction(value)
                mod3, mod5 = [rational.numerator *
                              pow(rational.denominator, -1, prime) % prime
                              for prime in (3, 5)]
                coordinates.append(f'{mod3} {mod5}\n')
                residues.append(mod3)
            packed.append('{} {}\n'.format(
                sum(1 << i for i, value in enumerate(residues) if value == 1),
                sum(1 << i for i, value in enumerate(residues) if value == 2)))
    compiler = os.environ.get('CXX', 'clang++')
    with tempfile.TemporaryDirectory(prefix='.review-seven-', dir=directory) as build:
        executables = {}
        for source in ('seven', 'review_seven'):
            executable = Path(build) / source
            subprocess.run([compiler, '-O3', '-std=c++17',
                            str(directory / f'{source}.cpp'), '-o', str(executable)],
                           check=True)
            executables[source] = executable
        primary = subprocess.run([str(executables['seven'])], input=''.join(packed),
                                 text=True, stdout=subprocess.PIPE, check=True)
        primary_masks = []
        for line in primary.stdout.splitlines():
            subset = list(map(int, line.split()))
            assert len(subset) == 7 and subset == sorted(set(subset))
            assert all(0 <= index < 48 for index in subset)
            primary_masks.append(sum(1 << index for index in subset))
        assert len(primary_masks) == len(set(primary_masks)) == 4240
        independent = subprocess.run([str(executables['review_seven'])],
                                     input=''.join(coordinates), text=True,
                                     stdout=subprocess.PIPE, check=True)
        independent_masks = list(map(int, independent.stdout.splitlines()))
        assert len(independent_masks) == len(set(independent_masks)) == 4240
        assert set(primary_masks) == set(independent_masks)
        canonical = ''.join(f'{mask}\n' for mask in sorted(primary_masks))
        print('Exact exception support sets agree: 4240')
        print('Sorted decimal-mask SHA256:', hashlib.sha256(canonical.encode()).hexdigest())


if __name__ == '__main__':
    main()
