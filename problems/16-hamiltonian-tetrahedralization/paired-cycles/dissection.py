"""Exact low-cost dissection tests for lifted convex polygons.

The allowed pieces are finite and checked from their signed local cells.
This test uses no vertices or cells outside those of the given input.
"""
from bases import *
from bisect import bisect_right

BIG = 100
SIGNS={(m,k):[pattern for cells,pattern in candidate_signs(m)
              if route(cells,m,range(k))]
       for m,k in ((4,3),(5,4),(5,5),(6,6))}


def sign(x):
    return (x>0)-(x<0)


def patterns(n):
    # Over (i,i^2), lift one site or two sites to either side of the plane.
    # Include two unequal alternating patterns for additional degeneracies.
    for a in range(n):
        yield [int(i==a) for i in range(n)]
        for b in range(a):
            for s in (-1,1):
                yield [int(i==a)+s*int(i==b) for i in range(n)]
    yield [i**3 for i in range(n)]
    yield [(-1)**i for i in range(n)]
    yield [0]*n


def test(h):
    n=len(h)
    v=tuple(range(n))
    def area(i,j,k):
        return (j-i)*(k-i)*(k-j)
    def det(t):
        return sum(s*h[i]*area(*other) for i,(other,s) in zip(t,boundary(t).items()))
    @lru_cache(None)
    def flat(row):
        return all(not det(row[:3]+(i,)) for i in row[3:])
    @lru_cache(None)
    def local(row,k):
        if len(row)==3:
            return 0 if k in (1,2) else BIG
        for signs in SIGNS.get((len(row),k),()):
            if all(sign(det(tuple(row[i] for i in q)))==s for q,s in signs.items()):
                return len(row)-3
        # Unique-outlier seven-block when the missing edge is last.
        if len(row)==7 and k==6 and flat(row[:3]+row[4:])and not flat(row):
            return 4
        return BIG

    @lru_cache(None)
    def optimal(row,bits):
        # Boundary bits in cyclic order. Each chord carries a mark on both sides.
        k=sum(bits)
        answer=BIG
        if (len(row)==3 or k>=len(row)-1) and len(row)<=7:
            j=(bits.index(False)+1 if False in bits else 0)
            answer=local(row[j:]+row[:j],k)
        if len(row)>3:
            for i,j in combinations(range(len(row)),2):
                if not 1<j-i<len(row)-1:
                    continue
                L=optimal(row[i:j+1],bits[i:j]+(True,))
                if L>=answer:continue
                R=optimal(row[:i+1]+row[j:],bits[:i]+(True,)+bits[j:])
                answer=min(answer,L+R)
        return answer

    def predicted(keep):
        k=len(keep)
        if flat(v):return BIG
        if k==4:
            if n==5:
                vac=(set(v)-set(keep)).pop()
                other=tuple(i for i in v if i!=(vac+3)%5)
                if flat(other):return BIG
            return 2
        assert k%3==0 and k>=3
        base=(2*k-2)//3
        residues=tuple(sum(j<i for j in keep)%3 for i in v)
        vac={residues[i] for i in v if i not in keep}
        if len(vac)>1:return base
        exposed={u for i in v if i not in keep for u in edge(n,i)}
        core=tuple(i for i in v if residues[i]not in vac or i in exposed)
        if not flat(core):return base
        defects=[sign(det(core[:3]+(j,))) for j in v]
        return base+int(max(defects.count(s) for s in (-1,1))<=1)

    totals=Counter()
    for k in (3,4,6,9):
        if k>=n:continue
        for keep in combinations(v,k):
            if n>=9 and k!=9 and (keep[0]!=0 or keep[-1]!=n-2 or h.count(0)<n-2):
                continue
            # For a plane the elementary triangular rule alone suffices to reject.
            expected=predicted(keep)
            actual=optimal(v,tuple(i in keep for i in v))
            assert actual==expected,(h,keep,expected,actual)
            totals[k,actual]+=1
    return totals


if __name__=='__main__':
    for m in range(4,11):
        counts=Counter()
        for h in patterns(m):
            counts.update(test(h))
        print(m,sum(counts.values()),dict(sorted(counts.items())),flush=True)
