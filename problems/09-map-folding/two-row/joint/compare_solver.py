"""Check the public Small.lean output against the interval algorithm.

Input lines give a width and a nonnegative integer for an accepted map.
The low bit is the first horizontal mountain flag. See checks/Small.lean
in the joint repository. Run this after checks/check_small.py on the
same output. That test enumerates physical orders independently.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'checks'))
from compare_formats import convert
from cubic import accepts


def compare(lines):
    actual = set()
    for line in lines:
        if not line.strip():
            continue
        n, code = map(int, line.split())
        if not (1 <= n <= 5 and 0 <= code < 2**(3*n-2)) or (n,code) in actual:
            raise ValueError((n,code))
        actual.add((n,code))

    tested = 0
    for n in range(1,6):
        for assignment in product('01', repeat=3*n-2):
            bits = ''.join(assignment)
            grouped = convert(2, n, bits)
            code = int(grouped[::-1], 2)
            if ((n,code) in actual) != accepts(bits):
                raise ValueError((n,code,bits))
            tested += 1
    print(f'All {tested} decisions match the interval test, including {len(actual)} folds.')


if __name__ == '__main__':
    compare(sys.stdin)
