"""Independent exact run counts for equal chains over the directed triangle."""
from fractions import Fraction
from itertools import product
from math import comb


def onto(s,r):
    return sum((-1)**(r-j)*comb(r,j)*j**s for j in range(r+1))


def counts(k,max_unused):
    caps=(k-1,k-1,k)
    # Track only the requested exact vacancy total, or all lengths if None.
    result=[0,0]
    for start in range(3):
        runs=[0]*3
        for length in range(1,sum(caps)+1):
            end=(start+length-1)%3
            runs[end]+=1
            if runs[end]>caps[end]:break
            directions=(start==1 and end==0,start in (1,2) and end in (0,2))
            if not any(directions):continue
            if max_unused is None:
                ways=1
                for c,r in zip(caps,runs):
                    ways*=sum((-1)**(r-j)*comb(r,j)*(j+1)**c for j in range(r+1))
            else:
                ways=0
                for vacant in product(range(max_unused+1),repeat=3):
                    if sum(vacant)!=max_unused:continue
                    term=1
                    for c,r,v in zip(caps,runs,vacant):
                        if v>c:
                            term=0
                            break
                        term*=comb(c,v)*onto(c-v,r)
                    ways+=term
            for i,allowed in enumerate(directions):
                if allowed:result[i]+=ways
    return result


if __name__ == '__main__':
    for k in (3,6,12,24,48):
        g,l=counts(k,None)
        gh,lh=counts(k,0)
        print(k,*(f"{float(x):.8f}" for x in
                  (Fraction(g,l),Fraction(gh,lh),Fraction(gh,g),Fraction(lh,l))))
    from triangle_drift import cycle_counts
    for k in (2,3,4):
        rows=[0]*(3*k)
        for i in range(3*k):
            for j in range(3*k):
                if (i//k==j//k and i<j) or (j//k-i//k)%3==1:
                    rows[i]|=1<<j
        before=cycle_counts(rows)
        rows[k-1]^=1<<k
        rows[k]^=1<<(k-1)
        after=cycle_counts(rows)
        for vacant in range(3*k-2):
            gained,lost=counts(k,vacant)
            assert after[3*k-vacant]-before[3*k-vacant]==gained-lost
    print("every length recounted at orders 6, 9, 12")
