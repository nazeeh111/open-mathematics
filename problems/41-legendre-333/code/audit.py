"""Reconstruct the paper's subgroup ledger and coefficient/count checks, using integers."""
from itertools import product
from math import gcd
from collections import Counter


def require(p):
    if not p:
        raise ValueError("audit failed")


# Stable generator order from Appendix A of arXiv:2607.20765v2.
GEN = [(),(73,),(112,),(10,),(121,),(211,),(73,154),(73,112),(10,64),
       (73,85),(73,121),(10,112),(10,46),(7,),(10,16),(31,),(10,64,82),
       (73,85,88),(73,121,154),(10,64,85),(10,28),(7,58),(4,),(7,16),
       (10,31),(10,19),(4,13),(7,22),(4,7),(4,7,13)]
ORBITS = [333,171,185,117,113,113,90,95,63,59,59,65,45,41,41,
          50,36,32,32,35,27,23,23,25,20,18,14,14,15,10]


def closure(a, g):
    out=set(a)
    power=g
    while power not in a:
        out.update(i*power%333 for i in a)
        power=power*g%333
    return frozenset(out)


def ledger():
    ker=set(i for i in range(333) if i%3==1 and gcd(i,333)==1)
    require(len(ker)==108)
    pending=[frozenset([1])]
    found=set(pending)
    while pending:
        h=pending.pop()
        for u in ker-h:
            new=closure(h,u)
            if new not in found:
                pending.append(new)
                found.add(new)
    seen=[]
    for i,gg in enumerate(GEN):
        h=frozenset([1])
        for g in gg:
            h=closure(h,g)
        seen.append(h)
        require(len({min(j*u%333 for u in h) for j in range(333)})==ORBITS[i])
    require(set(seen)==found and len(found)==len(GEN)==30)
    require(sum(len(h)>=9 for h in found)==19)
    reasons={}
    for i,h in enumerate(seen):
        order=len({x%37 for x in h})
        if 112 in h:
            why="three-point fibers"
        elif order%4==0:
            why="order four"
        elif order%9==0:
            why="order nine"
        elif order%6==0:
            why="order six"
        else:
            why="remaining"
        reasons.setdefault(why,[]).append(i)
    require(reasons["remaining"]==[0,1,3,4,5])
    for reason,indices in reasons.items():
        print(reason, *indices)
    require(len({i%111 for i in range(333) if (112*i-i)%333!=0})==74)
    require(sum(any((u*i-i)%333==111 for u in seen[7]) for i in range(333))==222)
    require(pow(167,18,37)==36 and pow(167,12,37)!=1)


def triples():
    rows=[]
    for a in range(-21,22,2):
        for b in range(a,22,2):
            c=1-a-b
            if b<=c<=21:
                rows.append((a,b,c))
    out=[(a,b) for a,b in product(rows,repeat=2)
         if sum(x*x for x in a+b)==446 and sum(x*x for x in a)<sum(x*x for x in b)]
    require(len(out)==9)
    for a,b in out:
        p=(3*sum(x*x for x in a)-1)//2
        print("triple",p,*a,*b)
    return out


def orbit_filter(q,n):
    return all(any((t-c-108)%(2*n)==0 for c in (-3,-1,1,3)) for t in q)


def square_count(values):
    d=Counter({(0,0):1})
    for t in sorted({v*v for v in values}):
        nxt=Counter()
        for (n,s),v in d.items():
            for m in range(19-n):
                if s+t*m<=594:
                    nxt[n+m,s+t*m]+=v
        d=nxt
    return d[18,594]


def value_counts():
    for h,expected in [(4,(20,9,2428992)),(6,(14,1,148428)),(9,(10,1,5292))]:
        v=sorted({s+h*(2*i-36//h) for s in (-1,1) for i in range(36//h+1)})
        d=Counter({(0,0):1})
        for _ in range(9):
            nxt=Counter()
            for (s,n),m in d.items():
                for t in v:
                    if n+t*t<=594:
                        nxt[s+t,n+t*t]+=m
            d=nxt
        got=len(v),square_count(v),sum(m for (s,n),m in d.items() if abs(s)==1)
        print("table2",h,*got)
        require(got==expected)
    require(square_count(range(1,38,2))==842)


def compressed_pairs():
    # Every ordered pair (i,j) must appear once with lag residue j-i, including carry.
    for d in (1,3,9,37,111,333):
        seen=bytearray(333**2)
        for r in range(d):
            for u in range(d):
                for x in range(u,333,d):
                    for y in range((u+r)%d,333,d):
                        if (y-x)%d!=r:
                            raise ValueError("lag residue")
                        seen[333*x+y]+=1
        require(min(seen)==max(seen)==1)
        print("compression",d,668-666//d,-666//d)


if __name__=="__main__":
    compressed_pairs()
    ledger()
    cases=triples()
    require([(a,b) for a,b in cases if orbit_filter(a+b,6)]==
            [((-9,-1,11),(-11,1,11))])
    require(not any(orbit_filter(a+b,9) for a,b in cases))
    require({q for ab in cases for q in ab if orbit_filter(q,9)}=={(-1,-1,3)})
    value_counts()
