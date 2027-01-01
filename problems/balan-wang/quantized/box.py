"""Enclose the exact maximum error constant using only integer operations.

All input rows are normalized to length one. Sign vectors are traversed
in Gray order up to overall sign. The reported upper endpoint covers
every block and sign. A named block and sign certify the lower endpoint.
"""
from itertools import combinations
from math import isqrt,lcm
from pathlib import Path
from fractions import Fraction as F
import argparse
from cell import norm,dot,read,save,need,directions,normal_table


def block_bound(rows,ns,bits,b):
    vectors = [ns[b[:j]+b[j+1:]] for j in range(len(b))]
    pivots = [dot(rows[i],v) for i,v in zip(b,vectors,strict=True)]
    need(all(pivots),"singular block")
    common = lcm(*pivots)
    lengths = [isqrt(norm(rows[i])<<(2*bits)) for i in b]
    vectors = [[x*(common//d) for x in v] for d,v in zip(pivots,vectors,strict=True)]
    error = sum(isqrt(norm(v))+1 for v in vectors)
    steps = [[a*y for y in v] for a,v in zip(lengths,vectors,strict=True)]
    z = list(map(sum,zip(*steps,strict=True)))
    best,mask = norm(z),0
    for k in range(1,1<<(len(b)-1)):
        j = (k&-k).bit_length()-1
        gray = k^(k>>1)
        change = -2 if gray>>j&1 else 2
        z = [x+change*y for x,y in zip(z,steps[j],strict=True)]
        score = norm(z)
        if score>best:
            best,mask = score,gray
    a = isqrt(best)
    scale = common<<bits
    return F(max(0,a-error),scale),F(a+error+1,scale),mask


def solve(data,digits=9):
    need(type(digits) is int and 1<=digits<=100,"precision in 1..100")
    rows = directions(data)
    ns = normal_table(rows)
    scale = 10**digits
    bits = 80+scale.bit_length()
    while True:
        lo,hi,who = -1,0,None
        for b in combinations(range(len(rows)),len(rows[0])):
            x,y,mask = block_bound(rows,ns,bits,b)
            if x>lo:
                lo,who = x,(b,mask)
            hi = max(hi,y)
        a = (scale*lo).__floor__()
        c = (scale*hi).__ceil__()
        if c-a<=2:
            break
        bits *= 2
    b,mask = who
    return {"format":"box-limit-v1","bits":bits,"digits":digits,
            "lower":a,"upper":c,"block":list(b),
            "sign":[-1 if mask>>j&1 else 1 for j in range(len(b))]}


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("input",type=Path)
    arg.add_argument("output",type=Path)
    arg.add_argument("--digits",type=int,default=9)
    opt = arg.parse_args()
    r = solve(read(opt.input),opt.digits)
    save(r,opt.output)
    print("H in",r["lower"],r["upper"],"times 10^-"+str(r["digits"]))


if __name__=="__main__":
    main()
