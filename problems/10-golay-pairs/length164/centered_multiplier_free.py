"""Allow an arbitrary second selector for each centered first selector at length 164."""
import argparse
from collections import Counter
import json
from pathlib import Path

from centered_multiplier import CASES, bilinear, choices, classify, character_solve, recover, regular_masks, sign_equations, star, verify
from search116 import parity_space


def scan(n,lo,hi,records):
    p,m=CASES[n]
    s,steps=choices(n,p,m)
    regular=regular_masks(n)
    count=Counter()
    gray=lo^(lo>>1)
    for j,step in enumerate(steps):
        if gray>>j&1: s^=step
    for i in range(lo,hi):
        if i>lo: s^=steps[(i&-i).bit_length()-1]
        count["first_selectors"]+=1
        if s in regular:
            count["regular_first"]+=1
            continue
        affine=parity_space(s,n)
        if affine is None: continue
        count["feasible_first"]+=1
        u,gens=affine
        for k in range(1<<len(gens)):
            if k: u^=gens[(k&-k).bit_length()-1]
            t=(s^u)^star(u,n)
            assert bilinear(n,s,t)==(3<<(n-1) if n%4==2 else 0)
            count["partners"]+=1
            if t in regular:
                count["regular_second"]+=1
                continue
            status,data=classify(n,s,t,12)
            if status=="unknown":
                witness=character_solve(sign_equations(n,s&~t,s&t))
                status,data=("walsh_unsat",None) if witness is None else ("signs",witness)
            assert status in ("parity","mod8","exact","walsh_unsat","signs")
            if status=="signs":
                rows=recover([[1-2*((data>>j)&1) if mask>>j&1 else 0 for j in range(n)]
                              for mask in (s&~t,s&t)])
                verify(rows)
                print("binary witness",rows,flush=True)
            count[status]+=1
            if records: records.write(f"{i}\t{s:x}\t{t:x}\t{status}\n")
    return count


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--n",type=int,choices=CASES,default=164)
    cli.add_argument("--begin",type=int,default=0)
    cli.add_argument("--end",type=int)
    cli.add_argument("--records",type=Path)
    args=cli.parse_args()
    dim=len(choices(args.n,*CASES[args.n])[1])
    hi=(1<<dim) if args.end is None else args.end
    assert 0<=args.begin<=hi<=1<<dim
    if args.records:
        with args.records.open("w") as f: result=scan(args.n,args.begin,hi,f)
    else: result=scan(args.n,args.begin,hi,None)
    print(json.dumps({"n":args.n,"begin":args.begin,"end":hi,"counts":result},sort_keys=True))
