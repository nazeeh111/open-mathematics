"""Enumerate normalized halves with a+b at least six at length 164."""
from argparse import ArgumentParser
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from even_factors import factors_squarefree, product
from golay_support import remainder

HALF=82
J=(1<<HALF)-1
PHI=(1<<41)-1
F,G=sorted(factors_squarefree(PHI))


def generate(e, r, s):
    """Take a palindromic or mirror half with fixed low bit, then impose divisibility."""
    first=J if e==1 else (1<<41)-1
    steps=[(1<<i)|(1<<(81-i)) for i in range(1,41)]
    def extra(b):
        return b if e==2 else (b ^ (b<<1) ^ (1<<82))
    modulus=1
    for v,power in ((F,r),(G,s)):
        for _ in range(power):
            modulus=product(modulus,v)
    base=remainder(extra(first),modulus)
    pivots={}
    free=[]
    for step in steps:
        col=remainder(extra(first^step),modulus)^base
        while col and col.bit_length() in pivots:
            v,d=pivots[col.bit_length()]
            col^=v
            step^=d
        if col:
            pivots[col.bit_length()]=col,step
        else:
            free.append(step)
    while base:
        v,d=pivots[base.bit_length()]
        base^=v
        first^=d
    assert len(free)==20 and not remainder(extra(first),modulus)
    return [first,*free]


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('e',type=int,choices=(1,2))
    parser.add_argument('r',type=int,choices=(0,1,2))
    a=parser.parse_args()
    print(' '.join(format(w,'x') for w in generate(a.e,a.r,2-a.r)))
