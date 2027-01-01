"""Audit the literal word program independently of the Boolean chart.

Run after verify-two-rows.sh, with LEAN_PATH set to the build directories.
The count below adds individual passes of the uniform schedule. The
verdict comes from a separate enumeration of the physical orders.
"""
from pathlib import Path
import argparse
import subprocess

from check import enumerate_stacks


ROOT = Path(__file__).resolve().parents[2]
CASES = ('', '11', '0000', '0', '0100', '1110101111010', '1000010000001',
         '1000010100000101')


def local(bits):
    """Read the four actual incident edges, including the final seam."""
    if len(bits) % 3 != 1:
        return False
    n = (len(bits)+2)//3
    seam = bits[1:2*n-2:2] + bits[2*n-2]
    for j in range(n-1):
        vertex = bits[2*j]+bits[2*n-1+j]+seam[j:j+2]
        if vertex.count('1') not in (1, 3):
            return False
    return True


def steps(bits):
    n = (len(bits)+2)//3
    m = 2*n
    length = 2*m
    cost = 10 + (121+81*length)
    if not local(bits):
        return cost
    cost += 4
    for _ in range(length):
        cost += 1194+3574+6
    cost += 3
    for _ in range(m):
        cost += 1
        for _ in range(length+1):
            cost += 48073+32130*length+4
        cost += 2
    cost += 2
    for _ in range(m):
        cost += 2367+1566*length+4
    return cost


def expected(cases):
    results = {}
    flip = str.maketrans('01', '10')
    for bits in cases:
        n = (len(bits)+2)//3
        if len(bits) not in results:
            results[len(bits)] = (enumerate_stacks(n)[1]
                                  if n and len(bits)==3*n-2 else {})
        positive = results[len(bits)]
        verdict = 'fold' if bits in positive or bits.translate(flip) in positive else 'reject'
        width = 2*(len(bits)+1).bit_length()+8
        yield f"{bits or 'empty'} {verdict} {width} bits {steps(bits)} steps"


def check(cases):
    lines = list(expected(cases))
    cmd = ['lean', '-j1', '-s', '131072', '-DwarningAsError=true',
           '--run', str(ROOT/'lean'/'RAMCheck.lean'), *cases]
    actual = subprocess.run(cmd, text=True, stdout=subprocess.PIPE, check=True)
    if actual.stdout.splitlines() != lines:
        raise ValueError((lines, actual.stdout))
    print(*lines, sep='\n')
    print('Checked word sizes, operation counts and physical answers on',
          len(cases), 'inputs.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--small', action='store_true', help='stop at two columns')
    check(CASES[:5] if parser.parse_args().small else CASES)
