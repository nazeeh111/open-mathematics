"""Test the Lean converter against an independent edge enumeration.

Run with the LEAN_PATH of the joint build. The grouped labels have
horizontal creases first and 1 for a mountain. Both directions are
tested on the same input, including all two-row words through width 5.
"""
from itertools import product
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[2]


def convert(h, n, bits):
    by_row = []
    for r in range(h):
        for c in range(n):
            if c+1 < n:
                by_row.append(('vertical', r, c))
            if r+1 < h:
                by_row.append(('horizontal', r, c))
    mountain = dict(zip(by_row, (b == '0' for b in bits), strict=True))
    return ''.join('1' if mountain[k] else '0' for k in sorted(by_row))


def samples():
    for h, top in [(1, 4), (2, 5), (3, 3), (4, 2)]:
        for n in range(1, top+1):
            for bits in product('01', repeat=(2*h-1)*n-h):
                x = ''.join(bits)
                y = convert(h, n, x)
                yield f"group {h} {x or 'empty'}", f"{n} {y or 'empty'}"
                yield f"raw {h} {n} {y or 'empty'}", x or 'empty'
    for query in ('raw 2 0 0', 'raw 0 1 empty', 'group 2 empty', 'group 0 00',
                  'raw 2 3 11', 'raw 2 5 00000000000000', 'group 3 10x',
                  'group 2 11', 'raw 3 1 010', 'group 4 empty'):
        yield query, 'invalid'


def check():
    cases = list(samples())
    cmd = ['lean', '-j1', '-s', '131072', '-DwarningAsError=true',
           '--run', str(ROOT/'lean'/'FormatCLI.lean')]
    inp = ''.join(q+'\n' for q,_ in cases)
    actual = subprocess.run(cmd, input=inp, text=True, stdout=subprocess.PIPE,
                            check=True).stdout.splitlines()
    for (q,expected), answer in zip(cases,actual,strict=True):
        if expected != answer:
            raise ValueError((q,expected,answer))
    print('Checked both input layouts on', (len(cases)-10)//2,
          'maps and rejected 10 malformed commands.')


if __name__ == '__main__':
    check()
