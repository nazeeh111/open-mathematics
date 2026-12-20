from functools import lru_cache
def outlines(word):
    # clockwise boundary, from convex corner to convex corner
    a=['R']
    d=1
    for c in word:
        if c in 'NS':a.append(c)
        else:
            a.append('C' if (c=='E')==d else 'R')
            d=1-d
    inner=a[1:][::-1]
    a+=['R']+[{'C':'R','R':'C'}.get(c,c) for c in inner]
    flip=0
    for k,c in enumerate(a):
        if c=='R' and flip==0:
            yield 'CC'+''.join(a[k+1:]+a[:k])
        if c in 'RC':flip^=1

def tab(w):
    n=len(w)
    parity=[0]
    for a in w:parity.append(parity[-1]+(a in 'RC'))
    @lru_cache(None)
    def F(i,j):
        if i>=j or (parity[i]-parity[j])%2==0:return set()
        if j==i+1:return {0} if w[i]=='C' else set()
        isplus=parity[i]%2==0
        u,b=(i,j-1) if isplus else (j-1,i)
        upper_free=i==0
        lower_free=(i==1 or j==1)
        out=set()
        # Match, skip, or touch the unbounded exterior
        if w[b] in 'NS':
            tails=F(i,j-1) if isplus else F(i+1,j)
            delta=1 if w[b]=='N' else -1
            if upper_free and tails:out.add(0)
            else:out.update(t+delta for t in tails)
            if w[u]==w[b] and 0 in F(i+1,j-1):out.add(0)
        if lower_free and w[u] in 'NS' and (F(i+1,j) if isplus else F(i,j-1)):
            out.add(0)
        for k in range(i+1,j-1):
            if w[k]!='R':continue
            a,c=F(i,k),F(k+1,j)
            if not isplus:a,c=c,a
            if 0 in c:out.update(a)
        if w[u]=='R':
            for z in range(i+1,j):
                a,c=(F(i+1,z),F(z,j)) if isplus else (F(i,z),F(z,j-1))
                if any(-v in c for v in a):
                    out.add(0);break
        if w[b]=='R':
            for z in range(i+1,j):
                a,c=(F(i,z),F(z,j-1)) if isplus else (F(z,j),F(i+1,z))
                if 0 in c:out.update(a)
        return set(range(-n,n+1)) if lower_free and out else out
    return 0 in F(0,n)
def fold(w):
    return any(tab(x) for x in outlines(w))
