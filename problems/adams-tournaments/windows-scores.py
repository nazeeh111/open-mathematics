"""Independent finite checks for the minimum-score argument in windows.tex."""
if not __debug__:
    raise SystemExit("Enable assertions")
from fractions import Fraction as Q
a=Q(1,512)
for title,x,y in [
 ('low score deficit', 16+8*a,17),('lower weight square', Q(5,8),Q(16,25)),
 ('weight denominator', Q(25,4)+5*a,7), ('number into z', Q(1,5),Q(1,4)-17*a),
 ('score cutoff',89+85*a,90), ('arc step',Q(3,2)+Q(193,2)*a,Q(7,4)),
 ('all vertices low',1+96*a,Q(5,4)), ('first max estimate',(1+7*(1+2*a))/(1-96*a),10),
 ('average estimate',(2+7*a)/(1-30*a),Q(9,4)),
 ('second max estimate',(1+Q(9,4)*(1+2*a))/(1-10*a),4),
 ('final estimate',13*Q(9,4),30), ('asymptotic density',2+2*a+30*a*a,3)]:
    assert x<y
    print(title,x,'<',y)

from itertools import combinations,permutations
from math import comb
from collections import Counter

def members(mask):
    while mask:
        i=mask & -mask
        yield i.bit_length()-1
        mask-=i

def orientation(n, edges, m):
    out=[0]*n
    for k, (i,j) in enumerate(edges):
        if (m>>k)&1: out[i]|=1<<j
        else: out[j]|=1<<i
    return out

for n in [4,5]:
    edges=list(combinations(range(n),2))
    tally=Counter()
    for m in range(1<<len(edges)):
        out=orientation(n,edges,m)
        scores=tuple(sorted(b.bit_count() for b in out))
        if min(scores)>=n-3:
            tally[scores]+=1
            if max(scores)<n-1:
                assert scores==((1,1,2,2) if n==4 else (2,2,2,2,2))
    print("eligible neighborhoods",n,tally)

n=6
edges=list(combinations(range(n),2))
N=1<<len(edges)
U=(1<<n)-1
cycle_masks=[]
for length in range(3,n+1):
    for perm in permutations(range(n),length):
        if perm[0]!=min(perm): continue
        need=mask=0
        for a,b in zip(perm,perm[1:]+perm[:1]):
            e=edges.index((min(a,b),max(a,b)))
            need|=1<<e
            if a<b: mask|=1<<e
        cycle_masks.append((need,mask))
cycle_counts=[sum(m&need==mask for need,mask in cycle_masks) for m in range(N)]
assert max(cycle_counts)>0 and min(cycle_counts)==0
checks=Counter()
for m in range(N):
    O=orientation(n,edges,m)
    I=[U^O[v]^(1<<v) for v in range(n)]
    degree=[o.bit_count() for o in O]
    d=min(degree)
    r=0; triangle=[0]*n
    for k,(v,u) in enumerate(edges):
        if not ((m>>k)&1): v,u=u,v
        R=(O[u]&I[v]).bit_count()
        S=(O[v]&I[u]).bit_count()
        triangle[v]+=R
        r=max(r,R)
        assert R-S-1==degree[u]-degree[v]
        checks["score gap"]+=1
        if R and not S:
            assert cycle_counts[m^(1<<k)]<cycle_counts[m]
            checks["strict shortcut descent"]+=1
    s=2*r-d-1
    L=sum(1<<v for v in range(n) if 4*degree[v]<=5*d)
    l=L.bit_count()
    D=sum(degree[v]-d for v in members(L))
    E=sum((O[v]&~L).bit_count() for v in members(L))
    assert 2*E==2*D+l*(2*d+1-l)
    for z,p in enumerate(degree):
        assert sum(degree[u] for u in members(O[z]))-comb(p,2)==triangle[z]
        assert 2*sum(degree[u]-d for u in members(O[z]))<=p*(p-d+s)
        a=(O[z]&L).bit_count()
        b=p-a
        delta=(L>>z)&1
        c=l-a-delta
        assert c==(I[z]&L).bit_count()
        assert r*c>=a*d-comb(a,2)+b*c-E
        assert c*(a+2*b-2*r)<=2*D+(2*d+1-l)*(c+delta)-a*delta
        checks["triangle, cutoff"]+=1
        if a and b and c: checks["mixed with c>0"]+=1
        if c and not delta: checks["outside with c>0"]+=1
print("all",N,"labeled tournaments",checks)
def reaches_all(out):
    seen=1
    frontier=1
    while frontier:
        new=0
        for v in members(frontier): new|=out[v]
        frontier=new&~seen
        seen|=frontier
    return seen==(1<<len(out))-1

P=1031
Q={i*i%P for i in range(1,P)}
for offset in (0,1):
    n=P-offset
    U=(1<<n)-1
    O=[sum(1<<j for j in range(n) if (j-i)%P in Q) for i in range(n)]
    I=[U^O[v]^(1<<v) for v in range(n)]
    assert all(all(O[v]>>u&1 for v in members(I[u])) for u in range(n))
    assert reaches_all(O) and reaches_all(I)
    degree=[o.bit_count() for o in O]
    d=min(degree)
    r=max((O[u]&I[v]).bit_count() for v in range(n) for u in members(O[v]))
    s=2*r-d-1
    assert s==offset and 512*s<=d
    assert n*d<=2*d*d+d+2*d*s+30*s*s and max(degree)<=d+4*s
    W=[1 if offset==0 else 772-deg for deg in degree]
    B=sum(W)
    assert all(W[v]*degree[v]==sum(W[u] for u in members(I[v])) for v in range(n))
    assert sum((2*deg+1)*w*w for deg,w in zip(degree,W))==B*B
    assert sum((deg-d)*w for deg,w in zip(degree,W))<=s*B
    assert sum((deg-d-s)*deg*w for deg,w in zip(degree,W))<=0
    print("verified strong",n,"degrees",Counter(degree),"r",r,"s",s,"unnormalized w",Counter(W))
