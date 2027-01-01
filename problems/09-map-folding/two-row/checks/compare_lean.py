"""Challenge the Lean entry point with the physical order census.

Use the LEAN_PATH from a completed joint build. Each bit string up
to the requested length is sent to the actual Lean interpreter. The
reference answer comes from the physical pages alone. No grammar or
compass encoder supplies the expected answer.
"""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import subprocess

from check import enumerate_stacks

ROOT = Path(__file__).resolve().parents[2]


def test(width):
    cache = {}
    for n in range(1, width+1):
        _, first = enumerate_stacks(n)
        cache[3*n-2] = set(first)
    flip = str.maketrans('01','10')
    executable = ['lean','-j','1','-s','131072','-DwarningAsError=true',
                  '--run',str(ROOT/'lean'/'TwoRowCLI.lean')]
    # Keep stdin and stdout bounded by the requested length range.
    samples = [''.join(x) for k in range(3*width-1) for x in product('01',repeat=k)]
    run = subprocess.run(executable, input='\n'.join(samples)+'\n', text=True,
                         stdout=subprocess.PIPE, check=True)
    answers = run.stdout.splitlines()
    yes = Counter()
    for bits, actual in zip(samples,answers,strict=True):
        orders = cache.get(len(bits))
        ok = orders is not None and (bits in orders or bits.translate(flip) in orders)
        expected = 'fold' if ok else 'no fold'
        if expected != actual:
            raise ValueError((bits,expected,actual))
        if ok:
            yes[len(bits)] += 1
    print('Compared',len(samples),'bit strings of lengths 0 through',3*width-2)
    print('Rejected',sum(1 for w in samples if len(w) not in cache),'malformed lengths')
    for size in sorted(cache):
        print('bits',size,'fold',yes[size],'no fold',2**size-yes[size])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--width',type=int,default=5,choices=range(1,8))
    test(parser.parse_args().width)
