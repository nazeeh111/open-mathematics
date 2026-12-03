"""Exact Walsh transform of a direct, rotation-rooted cycle census."""
from itertools import combinations
from math import comb, factorial
from triangle_drift import cycle_counts


def transform(values):
    a=values.copy()
    stride=1
    while stride<len(a):
        for first in range(0,len(a),2*stride):
            for i in range(first,first+stride):
                a[i],a[i+stride]=a[i]+a[i+stride],a[i]-a[i+stride]
        stride*=2
    return a


def predicted(n,length,pairs,mask):
    """Coefficient multiplied by 2^length, including its orientation sign."""
    if mask==0:return comb(n,length)*factorial(length-1)
    nbr=[[] for _ in range(n)]
    for bit,(i,j) in enumerate(pairs):
        if mask>>bit&1:
            nbr[i].append(j)
            nbr[j].append(i)
    if any(len(a)>2 for a in nbr):return 0
    seen=set()
    paths=0
    sign=1
    for start in sorted(range(n),key=lambda v:len(nbr[v])):
        if not nbr[start] or start in seen:continue
        prev=None
        v=start
        edges=0
        closed=len(nbr[start])==2
        while v not in seen:
            seen.add(v)
            following=[w for w in nbr[v] if w!=prev]
            if not following:break
            w=following[0]
            edges+=1
            sign*=1 if v<w else -1
            prev,v=v,w
        if edges%2:return 0
        if closed:
            return 2*sign if edges==mask.bit_count()==length else 0
        paths+=1
    s=mask.bit_count()
    if length<s+paths:return 0
    return sign*2**paths*comb(n-s-paths,length-s-paths)*factorial(length-s-1)


for n in range(3,7):
    pairs=list(combinations(range(n),2))
    N=1<<len(pairs)
    counts=[]
    for m in range(N):
        rows=[0]*n
        for bit,(i,j) in enumerate(pairs):
            u,v=(j,i) if m>>bit&1 else (i,j)
            rows[u]|=1<<v
        counts.append(cycle_counts(rows))
    for length in range(3,n+1):
        coeffs=transform([row[length] for row in counts])
        for mask,actual in enumerate(coeffs):
            assert actual*(1<<length)==N*predicted(n,length,pairs,mask)
    marked=sum(all(counts[m^1][j]<counts[m][j] for j in range(3,n+1)) for m in range(N))
    print(n,"coefficients",N*(n-2),"strict at every length for pair 0,1",marked,"of",N)
