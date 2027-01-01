"""Find the strongest opposite swap at the middle contraction rank.

An incident label can be prescribed. With --anchor the result includes
squared gains using only ratios involving this label. Run --check for the
stored benchmark. All arithmetic in the search uses the standard library.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import json
from solve import rows,need,save,ratio,root,volumes,members

HERE = Path(__file__).resolve().parent


def distances(n):
    k = (n-1)//2
    if n%2:
        return {k//2}
    return {k//2,(k+1)//2}.difference({0})


def best_pair(table,n,m,i,j,wanted):
    a = 1<<i
    b = 1<<j
    subset = sorted((F(table[t^a^b],v),t^a) for t,v in table.items() if t&a and not t&b)
    peak = F(0)
    high,low = subset[-1][0],subset[0][0]
    for v,t in reversed(subset):
        if v<=low*peak:
            break
        for u,s in subset:
            if v<=u*peak:
                break
            if (s&~t).bit_count() in wanted:
                peak,one,two = v/u,t,s
                break
    need(peak>=1 and high/low<=peak*peak,"middle comparison")
    return peak,one,two,low,high


def search(data,anchor=None):
    a = rows(data)
    n,m = len(a),len(a[0])
    need(anchor is None or type(anchor) is int and 0<=anchor<n,"anchor")
    table = volumes(a)
    ds = distances(n)
    gains = [F(1)]*n
    ceiling,peak = F(1),F(0)
    pairs = combinations(range(n),2) if anchor is None else ((anchor,j) for j in range(n) if j!=anchor)
    for i,j in pairs:
        v,t,s,low,high = best_pair(table,n,m,i,j,ds)
        if anchor is not None:
            gains[j] = 1/(low*high)
        ceiling = max(ceiling,high/low)
        if v>peak:
            peak,edge = v,[i,j,members(t,n),members(s,n)]
    need(ceiling<=peak**2,"diameter two")
    return {"format":"middle-swap-v1","anchor":anchor,"maximum":ratio(peak),
            "edge":edge,"spread":ratio(ceiling),
            "squared_gains":None if anchor is None else list(map(ratio,gains))}


def benchmark():
    s = ["array,middle_lo,middle_hi,anchor_lo,anchor_hi,spread_lo,spread_hi"]
    for path in sorted((HERE.parent/"orbits/unit").glob("*.json")):
        data = json.loads(path.read_text())
        x = search(data)
        y = search(data,0)
        a,b = root(F(*x["maximum"]),2)
        c,d = root(F(*y["maximum"]),2)
        e,f = root(F(*y["spread"]),2)
        s.append(",".join([path.stem,a,b,c,d,e,f]))
    need(len(s)==14,"input array set")
    return "\n".join(s)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path,nargs="?")
    p.add_argument("output",type=Path,nargs="?")
    p.add_argument("--anchor",type=int)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--check",action="store_true")
    group.add_argument("--table",action="store_true")
    z = p.parse_args()
    if z.check or z.table:
        need(z.input is z.output is z.anchor is None,"no paths or anchor for stored table")
        result = benchmark()
        if z.check:
            need(result==(HERE/"middle.csv").read_text(),"middle table")
            print("Computed the unrestricted and fixed-label middle tests for all 13 arrays.")
        else:
            print(result,end="")
    else:
        need(z.input and z.output,"pass the array and output paths")
        q = search(json.loads(z.input.read_text()),z.anchor)
        save(z.output,q)
        print("Square root of the middle ratio",*root(F(*q["maximum"]),2))
        print("Certified upper bound on optimal imbalance",root(F(*q["spread"]),1)[1])


if __name__=="__main__":
    main()
