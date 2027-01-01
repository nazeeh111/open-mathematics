"""Fixed opposite-exchange tests in number proportional to the maximal minors.

A test (j,S,T) for anchor a compares p[S+j]*p[T+a] with p[S+a]*p[T+j].
The list depends only on the dimensions and a. Labels start at zero.
The lower bound and the gains can be audited without trusting this list.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb, isqrt
from pathlib import Path
from solve import rows, volumes, ratio, members, need, root, save

HERE = Path(__file__).resolve().parent


def prime(k):
    return next(p for p in range(k,k//2,-1) if p>1 and
                all(p%j for j in range(2,isqrt(p)+1)))


def correction(v, group):
    """Return the labels to drop and add in the group, or None at a center."""
    p = len(group)
    inside = [i for i,x in enumerate(group) if v>>x&1]
    shift = -sum(inside)%p
    if not shift or len(inside)==p:
        return None
    for i in inside:
        j = group[(i+shift)%p]
        if not v>>j&1:
            return group[i],j
    raise ValueError("nonzero translation has no proper nonempty invariant set")


def retained(m,a,groups_count=2):
    """Pairs (j,S) encode edges from S to S+j in the two levels."""
    n,k = 2*m-1,m-1
    need(type(m) is int and m>=3 and type(a) is int and 0<=a<n,"m >= 3 and a row label")
    labels = [i for i in range(n) if i!=a]
    need(type(groups_count) is int and groups_count in (2,3),"number of groups")
    if k==2 and groups_count==3:
        return {(j,sum(1<<i for i in u)) for j in labels
                for u in combinations([i for i in labels if i!=j],k)}
    p = prime(2*k//groups_count)
    groups = [labels[i*p:(i+1)*p] for i in range(groups_count)]
    targets = [[] for _ in groups]
    for j in labels:
        choices = [i for i,g in enumerate(groups) if j not in g][:groups_count-1]
        for i in choices:
            targets[i].append(j)
    edges = set()
    for size in (k,k+1):
        for u in combinations(labels,size):
            v = sum(1<<x for x in u)
            for group,js in zip(groups,targets):
                move = correction(v,group)
                if move is None:
                    if size==k:
                        edges.update((j,v) for j in js if not v>>j&1)
                    continue
                i,h = move
                if size==k:
                    # v -> v+h -> v+h-i
                    edges.add((h,v))
                    edges.add((i,v^(1<<i)^(1<<h)))
                else:
                    # v -> v-i -> v-i+h
                    edges.add((i,v^(1<<i)))
                    edges.add((h,v^(1<<i)))
    need(0<len(edges)<(6 if groups_count==2 else 12)*comb(n,m),"edge count")
    return edges


def hubs(free,k):
    """A path in one middle sphere meeting every other middle sphere."""
    d = k//2
    r,c = free[:k],free[k:]
    left = r[:k-d]+c[:d]
    right = r[d:]+c[-d:]
    b = sum(1<<i for i in r)
    v = sum(1<<i for i in left)
    out = [v]
    for x,y in zip(sorted(set(left)-set(right)),sorted(set(right)-set(left)),strict=True):
        v ^= (1<<x)|(1<<y)
        out.append(v)
    need(len(out)==k and all((u&~b).bit_count()==d for u in out),"auxiliary path")
    return b,out


def links(m,a,edges,groups_count=2):
    """Use a common length-k list of auxiliary contexts for each direction."""
    k,n = m-1,2*m-1
    d = k//2
    tests = set()
    pool = {}
    for j in range(n):
        if j==a:
            continue
        r,path = hubs([x for x in range(n) if x not in (a,j)],k)
        pool[j] = path
        for u in path:
            tests.add((j,min(u,r),max(u,r)))
    for j,s in edges:
        for u in pool[j]:
            if (s&~u).bit_count()==d:
                tests.add((j,min(u,s),max(u,s)))
                break
        else:
            raise ValueError("no auxiliary context at the middle distance")
    need(comb(n,m)<=4*len(tests)<(24 if groups_count==2 else 48)*comb(n,m),"test count")
    return tests


def describe(m,a,groups_count=2):
    k,n,d = m-1,2*m-1,(m-1)//2
    edges = retained(m,a,groups_count)
    tests = links(m,a,edges,groups_count)
    full = k*comb(2*k,k)*comb(k,d)*comb(k-1,d)//2
    return comb(n,m),len(edges),len(tests),full


def search(data,a=0,groups_count=2):
    x = rows(data)
    n,m = len(x),len(x[0])
    need(n==2*m-1 and m>=3,"critical count and m >= 3")
    edges = retained(m,a,groups_count)
    tests = links(m,a,edges,groups_count)
    b = 1<<a
    det = volumes(x)
    def r(j,s):
        return F(det[s|(1<<j)],det[s|b])

    best = None
    for j,s,t in tests:
        v = r(j,s)/r(j,t)
        if v<1:
            v,s,t = 1/v,t,s
        rec = (v,j,s,t)
        if best is None or rec>best:
            best = rec
    f,j,s,t = best
    # The maximum on retained edges is sqrt(h) after rescaling.
    # Two groups give paths of length at most ten, three at most six.
    low,high = {},{}
    for q,u in edges:
        v = r(q,u)
        low[q],high[q] = min(v,low.get(q,v)),max(v,high.get(q,v))
    need(len(low)==n-1,"missing direction")
    h = max(high[i]/low[i] for i in low)
    need(h<=f**4,"two-step estimate")
    g = [F(1) if i==a else 1/(low[i]*high[i]) for i in range(n)]
    return {"format":"opposite-bounds-v1","anchor":a,"test":[j,members(s,n),members(t,n)],
            "ratio":ratio(f),"squared_gains":[ratio(y) for y in g],
            "upper":ratio(h**(5 if groups_count==2 else 3))}


def benchmark():
    lines = ["array,groups,blocks,edges,tests,all_fixed_anchor_tests,lower_floor,lower_ceiling"]
    for path in sorted((HERE.parent/"orbits/unit").glob("*.json")):
        data = json.loads(path.read_text())
        for g in (2,3):
            out = search(data,groups_count=g)
            count = describe(len(data["rows"][0]),0,g)
            lines.append(",".join(map(str,(path.stem,g,*count,*root(F(*out["ratio"]),2)))))
    need(len(lines)==27,"benchmark size")
    return "\n".join(lines)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path,nargs="?")
    p.add_argument("output",type=Path,nargs="?")
    p.add_argument("--anchor",type=int,default=0)
    p.add_argument("--groups",type=int,choices=[2,3],help="two by default, three for a smaller exponent")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--list",type=int,metavar="M",help="emit the fixed tests as JSON lines")
    mode.add_argument("--counts",type=int,metavar="M",help="count tests in dimension M")
    mode.add_argument("--table",action="store_true")
    mode.add_argument("--check",action="store_true")
    z = p.parse_args()
    m,a = z.list if z.list is not None else z.counts,z.anchor
    groups = z.groups or 2
    if m is not None or z.table or z.check:
        need(z.input is z.output is None,"unexpected files")
        if m is not None:
            if z.list is not None:
                for j,s,t in sorted(links(m,a,retained(m,a,groups),groups)):
                    print(json.dumps([a,j,members(s,2*m-1),members(t,2*m-1)]))
            else:
                b,e,l,h = describe(m,a,groups)
                print(f"{b} blocks, {e} retained edges, {l} tests out of {h} fixed-anchor tests.")
        else:
            need(a==0 and z.groups is None,"benchmark uses row zero and both group counts")
            value = benchmark()
            if z.check:
                need((HERE/"panel.csv").read_text()==value,"fixed list table")
                print("Verified fixed test counts and lower estimates for 13 arrays.")
            else:
                print(value,end="")
        return
    need(z.input and z.output,"pass input and output paths")
    out = search(json.loads(z.input.read_text()),a,groups)
    save(z.output,out)
    print("Lower bound on optimal imbalance",root(F(*out["ratio"]),2)[0])
    print("Upper bound from retained edges",root(F(*out["upper"]),1)[1])


if __name__=="__main__":
    main()
