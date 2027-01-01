"""Sparse exact inclusion laws on all m-subsets of n labels.

The output is a list of blocks with integer masses adding to the reduced
denominator q of m/n. It includes two equal-mass slots with a large difference.
This is the combinatorial input to the theorem. No sensor matrix is read.
"""
import argparse
import json
from math import gcd


def need(ok,why):
    if not ok:
        raise ValueError(why)


def dyadic(p,q):
    """Construct on q base labels. Replicate them only at the last step."""
    h = max(8,(6*q+min(p,q-p)-1)//min(p,q-p))
    if q<2*h:
        slots = [(1,sorted((i+t)%q for t in range(p))) for i in range(q)]
        return slots,(0,min(p,q-p))
    sizes = []
    n = q
    while n>=3*h:
        k = h+(n-h)%2
        sizes.append(k)
        n = (n-k)//2
    sizes.append(n)
    slots = []
    targets = [p]*q
    n = q
    for i,k in enumerate(sizes):
        n = (n-k)//2
        floor,rem = divmod(p*n,q)
        new = [floor+int(j<rem) for j in range(q)]
        counts = [old-2*r for old,r in zip(targets,new,strict=True)]
        need(min(counts)>=0 and max(counts)<=k and sum(counts)==p*k,"level counts")
        start = len(slots)
        level = [[] for _ in range(k)]
        pos = 0
        for label,count in enumerate(counts):
            for j in range(count):
                level[pos%k].append(label)
                pos += 1
        slots.extend((1<<i,b) for b in level)
        targets = new
    need(n==0 and not any(targets),"telescoping")
    # Choose a large directed difference between two top-level slots.
    _,i,j = max((len(set(b)-set(c)),i,j) for i,b in enumerate(level) for j,c in enumerate(level))
    return slots,(start+i,start+j)


def check(plan):
    n,m = plan["n"],plan["m"]
    need(type(n) is int and type(m) is int and 0<m<n,"dimensions")
    d = gcd(n,m)
    p,q = m//d,n//d
    w = plan["slots"]
    need(plan["denominator"]==q and type(w) is list and len(w)>=2,"law")
    counts = [0]*n
    total = 0
    for t,labels in w:
        need(type(t) is int and t>0 and type(labels) is list and
             len(labels)==m and all(type(i) is int and 0<=i<n for i in labels)
             and sorted(set(labels))==labels,"slot")
        for i in labels:
            counts[i] += t
        total += t
    need(total==q and all(u==p for u in counts),"equal inclusion")
    i,j = plan["distinguished"]
    need(type(i) is int and type(j) is int and 0<=i<len(w) and 0<=j<len(w) and i!=j,"indices")
    h = max(8,(6*q+min(p,q-p)-1)//min(p,q-p))
    need(w[i][0]==w[j][0] and 6*h*w[i][0]>=q,"distinguished masses")
    need(4*q*q*len(set(w[i][1])-set(w[j][1]))>=min(p,q-p)**2*n,"difference")
    return len(w)


def plan(n,m):
    need(type(n) is int and type(m) is int and 0<m<n,"dimensions")
    d = gcd(n,m)
    p,q = m//d,n//d
    slots,pair = dyadic(p,q)
    out = dict(n=n,m=m,denominator=q,distinguished=list(pair),
               slots=[[w,[d*i+j for i in b for j in range(d)]] for w,b in slots])
    check(out)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("m",type=int)
    parser.add_argument("--json",action="store_true")
    opt = parser.parse_args()
    p = plan(opt.n,opt.m)
    if opt.json:
        print(json.dumps(p))
    else:
        w = p["slots"]
        i,j = p["distinguished"]
        print(len(w),"slots,",len({tuple(t[1]) for t in w}),"distinct blocks.")
        print("Highlighted slots",i,j,"have mass",w[i][0],"/",p["denominator"],
              "each. Changes in each direction:",len(set(w[i][1])-set(w[j][1])))


if __name__=="__main__":
    main()
