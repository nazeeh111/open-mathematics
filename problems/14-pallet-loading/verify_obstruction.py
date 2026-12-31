"""Seven columns. An exact lower bound from 31 sampled vertical lines."""
from collections import deque
from functools import lru_cache
from itertools import product
if not __debug__:raise RuntimeError("Enable assertions")

def rows():
    # Formal s=15, t=10. Coordinates here have been doubled.
    points=[1]
    for i in range(1,7):
        r=15*i+i%2
        points.extend((r-9,r-7,r-3,r-1,r+1))
    for mask in range(1,128):
        I=[i for i in range(7) if (mask>>i)&1]
        if len(I)%2==0:continue
        h=sum(((mask%2**i).bit_count()%2)<<(i-1) for i in range(1,7))
        options=[]
        for j,i in enumerate(I):
            H=j%2
            F=[0] if i==0 else [10] if i==6 else range((i+H)%2,11,2)
            options.append(F)
        for K in product(*options):
            if any(a+1==b and u<v for a,b,u,v in zip(I,I[1:],K,K[1:])):
                continue
            blocks=[]
            for j,(i,k) in enumerate(zip(I,K)):
                x=15*i-k+j%2
                u=15*(i+1)-k+1-j%2
                blocks.append(sum(1<<l for l,w in enumerate(points) if x<w<u))
            central=tuple((5*i,j%2) for j,i in enumerate(I) if 2<=i<=4)
            yield (h,tuple(blocks),central)

full=2**31-1
choices=sorted(set(rows()))
# For each adjacent pair, forbid rows with one block spanning that pair
# when the two sampled bits disagree.
forbid=[0]*30
for r,(h,A,C) in enumerate(choices):
    for b in A:
        for k in range(30):
            if (b>>k)&(b>>(k+1))&1:forbid[k]|=1<<r

@lru_cache(None)
def moves(g):
    ok=(1<<len(choices))-1
    for k in range(30):
        if ((g>>k)^(g>>(k+1)))&1:ok&=~forbid[k]
    out=[]
    while ok:
        bit=ok&-ok
        ok-=bit
        h,A,C=choices[bit.bit_length()-1]
        cost=3-sum((-1)**(a+((g>>k)&1)) for k,a in C)
        out.append((g^sum(A),h,cost))
    return out

@lru_cache(None)
def directions(g):
    up=down=0
    for i in range(6):
        w=g>>(5*i)
        if (~w)&(w>>1)&31:up|=1<<i
        if w&(~w>>1)&31:down|=1<<i
    return up,down

def legal(g,h,k):
    if min(h,k)<0:return True
    up,down=directions(g)
    return not ((up&h&~k) or (down&~h&k))

start=(full,-1,0)
D={start:0}
Q=deque([start])
while Q:
    g,h,r=Q.popleft()
    for u,k,c in moves(g):
        d=D[g,h,r]+c
        y=(u,k,(r+1)%4)
        if d<=4 and d<D.get(y,5) and legal(g,h,k):
            D[y]=d
            Q.append(y)

ends={}
for (g,h,r),d in D.items():ends.setdefault(g,[]).append((h,r,d))
joins=set()
for g,A in ends.items():
    for u,k,c in moves(g):
        if full^u not in ends:continue
        for h,r,d in A:
            if d+c>8 or not legal(g,h,k):continue
            for l,s,e in ends[full^u]:
                if d+c+e<=8 and legal(u,k,l):
                    joins.add(((r+1+s)%4,d+c+e))
print(len(choices),len(D),sorted(joins))
assert joins=={(1,8)}
