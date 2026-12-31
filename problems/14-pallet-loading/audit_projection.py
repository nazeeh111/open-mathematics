"""Second implementation of the 31-line obstruction and its sampling map.

Independently construct rows in horizontal order. Keep only projected intervals
on which the vertical bits agree, check cut directions on bit strings, and
join forward and backward paths. No masks from the appendix are imported.
"""
from itertools import product
from collections import Counter,deque,defaultdict
from functools import lru_cache
if not __debug__:raise RuntimeError('Please enable assertions')

def samples(t,s):
    a=[1]
    for i in range(1,7):
        # The admissible doubled endpoints at this seam have step two.
        cuts=list(range(s*i+i%2-t,s*i+i%2+1,2))
        a.extend([cuts[0]+1,cuts[1]+1,cuts[-2]-1,cuts[-1]-1,cuts[-1]+1])
    return a

def footprint(positions,s,i,h,k):
    x=s*i+h-k
    return tuple(j for j,u in enumerate(positions) if 0<u-x<s+1-2*h)

target=samples(10,15)
checked=0
for t in range(10,121,2):
    for s in [t+3,t+5,2**160+1]:
        pts=samples(t,s)
        for i,h in product(range(7),range(2)):
            for k in range((i+h)%2,t+1,2):
                key=k if k<=3 else (10+k-t if k>=t-3 else 4+k%2)
                tr=footprint(target,15,i,h,key)
                real=footprint(pts,s,i,h,k)
                assert 5*i in real and real==tr
                checked+=1

def gen(i,h,previous,prefix,marked):
    if i==7:
        if h:yield (prefix[:6],marked)
        return
    yield from gen(i+1,h,10,prefix+(h,),marked)
    levels=([0] if i==0 else [10] if i==6 else [0,1,2,3,4,5,7,8,9,10])
    for k in levels:
        if k>previous or (i+k+h)%2:continue
        pts=footprint(target,15,i,h,k)
        yield from gen(i+1,h^1,k,prefix+(h^1,),
                       marked+((pts[0],pts[-1],h if 2<=i<=4 else 2),))

types=sorted(set(gen(0,0,10,(),())))
assert len(types)==1458

# For every bit value and position, identify row descriptions whose interval
# includes it. A forbidden description sees both values on one interval.
bans=[0]*30
changes=[]
for r,(h,B) in enumerate(types):
    assert all(x[1]<y[0] for x,y in zip(B,B[1:]))
    change=''.join('1' if any(l<=i<=u for l,u,_ in B) else '0' for i in range(31))
    changes.append(int(change,2))
    for l,u,z in B:
        for k in range(l,u):bans[k]|=1<<r
allbits=2**31-1

@lru_cache(None)
def facts(g):
    a=f'{g:031b}'
    rises=set()
    drops=set()
    ok=(1<<len(types))-1
    for j in range(30):
        if a[j]==a[j+1]:continue
        (rises if a[j]=='0' else drops).add(j//5)
        ok&=~bans[j]
    V=[]
    while ok:
        k=ok.bit_length()-1
        ok-=1<<k
        h,B=types[k]
        loss=3
        for l,u,z in B:
            if z<2:loss+=-1 if a[l]==str(z) else 1
        V.append((g^changes[k],h,loss))
    return rises,drops,V

def compatible(u,h,k):
    if not h or not k:return True
    rises,drops,_=facts(u)
    return all(h[i]<=k[i] for i in rises) and all(h[i]>=k[i] for i in drops)

states={(allbits,(),0)}
expanded=set()
for budget in range(5):
    # Closure by zero-cost steps for each exact cost. Repeat occurrences are
    # handled separately whenever the paid costs differ.
    if not budget:
        pools=[set() for _ in range(5)]
        pools[0].update(states)
    frontier=deque(pools[budget])
    while frontier:
        g,h,r=frontier.popleft()
        expanded.add((g,h,r))
        for u,k,c in facts(g)[2]:
            y=(u,k,(r+1)%4)
            d=budget+c
            if d>4 or y in pools[d] or not compatible(g,h,k):continue
            pools[d].add(y)
            if d==budget:frontier.append(y)

index=defaultdict(list)
for cost,data in enumerate(pools):
    for g,h,r in data:index[g].append((h,r,cost))
assert len(expanded)==16357
joined=set()
for g,left in index.items():
    for u,k,c in facts(g)[2]:
        right=index.get(allbits-u)
        if not right:continue
        for h,i,d in left:
            if not compatible(g,h,k):continue
            for l,j,e in right:
                if d+c+e<=8 and compatible(u,k,l):
                    joined.add(((i+j+1)%4,d+c+e))
assert joined=={(1,8)}
print('PASS',checked,'block footprints;',len(types),'row types;',
      len(expanded),'prefix states; exact-cost pools',list(map(len,pools)),
      'joins',sorted(joined))
