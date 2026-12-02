"""Search for odd Gaussian lifts of squared norm less than the field prime."""
from argparse import ArgumentParser
from itertools import combinations_with_replacement, product
import json
from math import isqrt


def scan(p, width):
    root = next(i for i in range(2,p) if (1+i*i)%p==0)
    phases = (1,root,p-1,p-root)
    rep = [min(x*u%p for u in phases) for x in range(p)]
    classes = sorted(set(rep[1:]))
    # Values at least p are all interchangeable for this strict test.
    costs = [[p,p] for _ in range(p)]
    side = range(-isqrt(p),isqrt(p)+1)
    for a,b in product(side,repeat=2):
        norm = a*a+b*b
        r = (a+root*b)%p
        parity = norm%2
        costs[r][parity] = min(costs[r][parity],norm)
    rotated = {s:[costs[x*s%p] for x in range(p)] for s in classes}
    representatives = 0
    remaining = []
    inv = {r:pow(r,-1,p) for r in classes}
    for tail in combinations_with_replacement(classes,width-1):
        w = (1,)+tail
        # Each lexicographic minimum contains 1. To compare with another
        # normalized representative it suffices to send one entry to 1.
        if any(tuple(sorted(rep[x*inv[r]%p] for x in w))<w for r in set(tail)):
            continue
        representatives += 1
        for table in rotated.values():
            even,odd=0,p
            for x in w:
                a,b=table[x]
                even,odd=min(even+a,odd+b,p),min(even+b,odd+a,p)
            if odd<p:
                break
        else:
            remaining.append(w)
    return {'classes':representatives,'surviving_coefficients':remaining}


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('width',type=int)
    cli.add_argument('--prime',type=int)
    args=cli.parse_args()
    if args.width<2 or (args.width>5 and args.prime is None):
        cli.error('use width 2 through 5 or specify a split prime at larger width')
    bound=args.width**args.width//2**(args.width-1)
    primes=[args.prime] if args.prime is not None else range(5,bound+1,4)
    report={}
    for p in primes:
        if p<5 or p%4!=1 or any(p%d==0 for d in range(2,isqrt(p)+1)):
            if args.prime is not None:
                cli.error('require an odd prime congruent to one modulo four')
            continue
        report[p]=scan(p,args.width)
    print(json.dumps({'terms':args.width,'bound':bound,'primes':report},sort_keys=True,indent=2))
