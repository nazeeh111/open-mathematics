"""Independent sparse checks of all low-energy direction exclusions."""
from collections import Counter
import sys

assert __debug__
CAP = 29 if '--six' in sys.argv else 25
options = [[] for _ in range(5)]
for a in (0, 1, -1):
    for b in (0, 1, -1):
        options[(b-a)%5].append((a,b,(a!=0)+(b!=0)))

def search(P,Q):
    p,q=list(map(int,P)),list(map(int,Q))
    f=len(P)-1
    if f==1:
        return P,Q,10
    # Each appended pair (a,b) contributes q[j] a - p[j] b
    # to the coefficient j sites ahead. Pack one residue per byte.
    # At most 28 contributions per byte sum to at most 112.
    tails={(a,b):int.from_bytes(bytes((q[j]*a-p[j]*b)%5 for j in range(1,f+1)),'little')
           for group in options for a,b,_ in group}
    u=[1]*CAP
    v=[1]*CAP
    def rec(i,wt,pending):
        for a,b,cost in options[(pending & 255)%5]:
            u[i]=a
            v[i]=b
            w=wt+cost
            remain=(pending>>8)+tails[a,b]
            if a and b==-a and w in (5,10) and all(t%5==0 for t in remain.to_bytes(f,'little')):
                return i+1,w
            # Reserve two signs for the shared nonzero high endpoint.
            if i<CAP-1 and w<=8:
                hit=rec(i+1,w,remain)
                if hit:
                    return hit
        return None
    hit=rec(1,2,tails[1,1])
    if not hit:
        return None
    size,wt=hit
    assert sum(x*x+y*y for x,y in zip(u[:size],v[:size]))==wt
    for j in range(f+size):
        assert sum(q[j-i]*u[i]-p[j-i]*v[i] for i in range(size) if 0<=j-i<=f)%5==0
    return ''.join(str(t%5) for t in u[:size]), ''.join(str(t%5) for t in v[:size]),wt

def main():
    lows={}
    count=Counter()
    with open('directions.txt') as rows,open('witness.txt','w') as out:
        for num,line in enumerate(rows,1):
            p,q=line.split()
            w=search(p,q)
            if w is not None:
                a,b,weight=w
                lows[p,q]=weight
                count[weight]+=1
                print(p,q,a,b,weight,file=out)
            if num%5000==0:
                print('searched',num,'low',len(lows),flush=True)
    print('searched',num,'low',len(lows),'witness weights',dict(count),flush=True)
    if '--cross' in sys.argv:
        with open('catalog.txt') as rows:
            expected={(p,q) for p,q,status,*_ in map(str.split,rows) if status=='low'}
        assert expected==set(lows)
        print('independent excluded set equal')

if __name__=='__main__':
    main()
