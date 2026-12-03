"""Write all supports of a selected size dependent in the three factor lists over F3."""

import argparse
from fractions import Fraction
import json
from math import comb, gcd, lcm
from pathlib import Path
import re
import subprocess

from local_rank import pack, rank


def primitive(vector):
    rational = [Fraction(x) for x in vector]
    scale = lcm(*(x.denominator for x in rational))
    integer = [int(scale*x) for x in rational]
    divisor = gcd(*integer)
    assert divisor
    return [x//divisor for x in integer]


def main(executable, seed, destination, width=8, nine_input=None):
    terms = json.loads(seed.read_text())
    assert len(terms) == 48 and all(tuple(map(len,t)) == (16,16,16) for t in terms)
    forms = [[primitive(v) for v in t] for t in terms]
    for axis in range(3):
        left, right = (axis+1)%3, (axis+2)%3
        assert rank(pack([x*y for x in t[left] for y in t[right]])
                    for t in forms) == 48
    packed = [pack(v) for t in forms for v in t]
    source = ''.join(f'{one} {two}\n' for one, two in packed)
    command = [str(executable.resolve()), str(width)]
    if width == 10:
        command = [str(executable.resolve()), '--ten', str(nine_input)]
    with destination.open('w') as out:
        run = subprocess.run(command, input=source,
                             text=True, stdout=out, stderr=subprocess.PIPE,
                             check=True)
    previous = ()
    with destination.open() as out:
        count = 0
        for line in out:
            support = tuple(map(int,line.split()))
            assert len(support) == width and 0 <= support[0] < support[-1] < 48
            assert tuple(sorted(set(support))) == support and support > previous
            previous = support
            count += 1
    if width < 10:
        assert run.stderr.strip() == f'{comb(48,width)} subsets, {count} exceptions'
    else:
        summary = re.fullmatch(r'(\d+) nine-slot supports, (\d+) joins, (\d+) ten-slot supports',
                               run.stderr.strip())
        assert summary and int(summary[3]) == count
    print(f'{seed}: {run.stderr.strip()}; {destination}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable',type=Path)
    parser.add_argument('seed',type=Path)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--width',type=int,choices=(7,8,9,10),default=8)
    parser.add_argument('--nine-input',type=Path)
    args = parser.parse_args()
    if (args.width == 10) != (args.nine_input is not None):
        parser.error('--nine-input is required exactly when --width is 10')
    main(args.executable,args.seed,args.destination,args.width,args.nine_input)
