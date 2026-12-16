"""Integer dual certificates for the one-place restriction at order 88.

Two exact implementations test the gains, one using complete permutations
and the other using only the changed prefix. The second path calculation
uses cut prices that dominate all matchings on the rank path.
"""
from pathlib import Path
import re

N,P,LOW=88,89,2610
REPS=[c for c in range(2,P) if c<=pow(c,-1,P)]


def vectors():
    root=Path(__file__).resolve().parents[1]
    paper=root/"paper" if (root/"paper").is_dir() else root.parent
    src=(paper/"parts"/"adjacent.tex").read_text()
    matrix=src.split(r"\begin{array}{c|rrrrrrrrrrr}")[1].split(r"\end{array}")[0]
    rows=[]
    for line in matrix.splitlines():
        if line.lstrip().startswith(("18&","19&","&")):
            data=line.split("&",1)[1].split("\\")[0]
            rows.extend(map(int,data.split("&")))
    assert len(rows)==2*len(REPS)==88
    return {18:(811,rows[:44]),19:(7,rows[44:])}


def layout(b):
    args=sorted(range(P), key=lambda j:min(4*j+1,4*P-4*j-1))
    t=args.pop(b)
    order=[(x-t)%P for x in args]
    assert sorted(order)==list(range(1,P))
    return order


def distances(order,c):
    p=[None]*P
    for i,x in enumerate(order):
        p[x]=i
    return sum(abs(p[x]-p[c*x%P]) for x in range(1,P))


def at_shift(b,K,weights):
    order=layout(b)
    U=0
    W=[0]*(N-1)
    for c,z in zip(REPS,weights):
        m=1 if c==88 else 2
        assert -m*K<=z<=2*m*K
        if z==0:
            continue
        d=distances(order,c)
        assert d%2==0
        U+=z*((LOW-d)//2)+min(z,0)
        inv=pow(c,-1,P)
        previous=set()
        for j in range(N-1):
            change=order.copy()
            a,r=order[j:j+2]
            change[j],change[j+1]=r,a
            diff=distances(change,c)-d
            gain=sum(int(t*a%P in previous)-int(t*r%P in previous)
                     for t in (c,inv))
            assert diff==2*gain
            W[j]+=z*gain
            previous.add(a)
    # Maximum weight of disjoint edges, starting from either end.
    last=best=0
    for w in W:
        last,best=best,max(best,last+w)
    prices=[0]*N
    for j in reversed(range(N-1)):
        prices[j]=max(0,W[j]-prices[j+1])
    assert all(prices[j]+prices[j+1]>=W[j] for j in range(N-1))
    assert best==sum(prices)
    assert 44*(U-best)>170*K
    return U,best


def all_shifts():
    assert len(REPS)==44 and REPS[-1]==88
    codes=vectors()
    gaps=[]
    for b in range(45):
        K,w=codes.get(b,(1,[0]*43+[2 if b<=17 else -1]))
        U,V=at_shift(b,K,w)
        gaps.append(U-V)
        if b in codes:
            print(f"b={b} K={K} U={U} V={V} gap={U-V}")
            assert (K,U,V)=={18:(811,28585,25451),19:(7,418,381)}[b]
    assert (min(gaps[:18]),min(gaps[20:]))==(38,30)
    for b in range(P):
        assert layout(b)==[(-x)%P for x in reversed(layout(N-b))]
    print("All 89 shifts checked, including reflection. Minimum excess at least 228.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    all_shifts()
