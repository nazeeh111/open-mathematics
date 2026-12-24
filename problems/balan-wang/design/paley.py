"""Propose Paley brackets by bisection with integer characteristic polynomials."""
from pathlib import Path
import argparse
import json
from check_paley import prime,below,charpoly,seidel


def propose(p,masks,digits=10):
    prime(p)
    d=10**digits
    c=seidel(p)
    lo=d-1
    witness=None
    for s in masks:
        poly=charpoly(s,p,c)
        if below(poly,lo,d,p):
            continue
        low,high=0,lo
        if not below(poly,low,d,p):
            raise ArithmeticError('singular, or rounding precision exhausted')
        while high>low+1:
            mid=(low+high)//2
            if below(poly,mid,d,p):
                low=mid
            else:
                high=mid
        lo=low
        witness=s
        print('improvement',s,lo,flush=True)
    if witness is None or not lo or not below(charpoly(witness,p,c),lo,d,p):
        raise ArithmeticError('insufficient precision')
    hi=lo+1
    if below(charpoly(witness,p,c),hi,d,p,True):
        hi+=1
    return dict(format='bw-paley-v1',p=p,lo=lo,hi=hi,den=d,witness=witness,representatives=masks)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('prime',type=int)
    parser.add_argument('masks',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--digits',type=int,default=10)
    args=parser.parse_args()
    masks=list(map(int,args.masks.read_text().split()))
    record=propose(args.prime,masks,args.digits)
    # The data remains unverified until check_paley.py establishes coverage.
    args.out.write_text(json.dumps(record,indent=2)+'\n')
