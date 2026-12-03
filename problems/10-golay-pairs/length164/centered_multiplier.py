"""Exact centered multiplier search using ordinary GF(2) selector products."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT))
from even_factors import product
from fold_signs import character_solve, sign_equations
from golay_support import star
from search116 import regular_masks
from search4p import recover, verify
from signs_mod8 import classify

CASES={164:(41,37),202:(101,87),226:(113,49)}


def choices(n,p,m):
    c=(p-1)//2
    seen=set()
    pairs=[]
    for i in range(n):
        if i in seen: continue
        j=i
        orbit=set()
        while j not in orbit:
            orbit.add(j)
            j=(c+m*(j-c))%n
        reflected={n-1-x for x in orbit}
        assert not orbit&reflected and not (orbit|reflected)&seen
        seen.update(orbit|reflected)
        a=sum(1<<x for x in orbit)
        b=sum(1<<x for x in reflected)
        pairs.append((a,b))
    assert len(seen)==n and pairs[0][0]&1
    return sum(x for x,_ in pairs),[a^b for a,b in pairs[1:]]


def bilinear(n,s,t):
    v=s&t
    return product(s^(s<<1),t)^v^(v<<n)


def solve(columns,target):
    pivots={}
    kernel=[]
    for i,row in enumerate(columns):
        x=1<<i
        while row and (top:=row.bit_length()) in pivots:
            v,w=pivots[top]
            row^=v
            x^=w
        if row:
            pivots[row.bit_length()]=(row,x)
        else:
            kernel.append(x)
    origin=0
    while target:
        if target.bit_length() not in pivots:
            return
        v,w=pivots[target.bit_length()]
        target^=v
        origin^=w
    for i in range(1<<len(kernel)):
        if i: origin^=kernel[(i&-i).bit_length()-1]
        yield origin


def search(n,records):
    p,m=CASES[n]
    baseline,steps=choices(n,p,m)
    regular=regular_masks(n)
    span=[baseline,*steps]
    table=[[bilinear(n,s,t) for t in span] for s in span]
    columns=table[0].copy()
    rhs=3<<(n-1) if n%4==2 else 0
    s=baseline
    counts=Counter()
    for i in range(1<<len(steps)):
        if i:
            j=(i&-i).bit_length()-1
            s^=steps[j]
            columns=[a^b for a,b in zip(columns,table[j+1],strict=True)]
        counts["normalized_first_selectors"]+=1
        if s in regular:
            counts["regular_first_selectors"]+=1
        found=False
        for word in solve(columns[1:],columns[0]^rhs):
            found=True
            t=baseline
            while word:
                t^=steps[(word&-word).bit_length()-1]
                word &= word-1
            assert bilinear(n,s,t)==rhs
            counts["ordered_partners"]+=1
            if t in regular:
                counts["regular_second"]+=1
            status,data=classify(n,s,t,12)
            if status=="unknown":
                witness=character_solve(sign_equations(n,s&~t,s&t))
                status,data=("walsh_unsat",None) if witness is None else ("signs",witness)
            assert status in ("parity","mod8","exact","walsh_unsat","signs")
            if status=="signs":
                rows=recover([[1-2*((data>>i)&1) if mask>>i&1 else 0 for i in range(n)]
                              for mask in (s&~t,s&t)])
                verify(rows)
                print("binary witness",rows,flush=True)
            counts[status]+=1
            if records: records.write(f"{n}\t{s:x}\t{t:x}\t{status}\n")
        if found: counts["first_with_partners"]+=1
    print(json.dumps({"n":n,"p":p,"multiplier":m,"dimension":len(steps),"counts":counts},
                     sort_keys=True),flush=True)


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n",type=int,choices=CASES)
    cli.add_argument("--records",type=Path)
    args=cli.parse_args()
    if args.records:
        with args.records.open("w") as f: search(args.n,f)
    else: search(args.n,None)
