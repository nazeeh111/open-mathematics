"""Fresh tests from lag and coefficient equations. Uses only the pinned words."""
import time, itertools, json, math
from collections import Counter

def roots(p, k):
    r=next(i for i in range(p) if (i*i+1)%p==0)
    mod=p
    for _ in range(1,k):
        r+=mod*((-(r*r+1)//mod)*pow(2*r,-1,p)%p)
        mod*=p
        assert (r*r+1)%mod==0
    return r,mod-r

def gcd(x,y,p):
    x=[v%p for v in x]
    y=[v%p for v in y]
    while True:
        while y and not y[-1]:
            y.pop()
        if not y: return x
        while len(x)>=len(y):
            h=x[-1]*pow(y[-1],-1,p)
            for k,v in enumerate(reversed(y),1):
                x[-k]=(x[-k]-h*v)%p
            assert x.pop()==0
        x,y=y,x

def solve(C,p):
    n=len(C)
    for i in range(n):
        k=next((k for k in range(i,n) if math.gcd(C[k][i],p)==1),None)
        if k is None: return None
        C[i],C[k]=C[k],C[i]
        t=pow(C[i][i],-1,p)
        C[i]=[(u*t)%p for u in C[i]]
        for j in range(n):
            if j!=i:
                C[j]=[(u-v*C[j][i])%p for u,v in zip(C[j],C[i])]
    return tuple(row[-1] for row in C)

def candidate(a,b,t,d,p):
    # Reverse relation, unknowns w1,...,wd, equations 0,..., d-1
    if not d: return (1,)
    def c(j,h):
        return (a[j-d+h] if j-d+h>=0 else 0)-t*(b[j-h] if j>=h else 0)
    C=[[c(j,h) for h in range(1,d+1)]+[-c(j,0)] for j in range(d)]
    v=solve(C,p)
    if v is None: return None
    return (1,)+v

def failure(a,b,t,w,q):
    d=len(w)-1
    for j in range(len(a)):
        if sum(a[j-i]*w[d-i]-t*b[j-i]*w[i] for i in range(min(j,d)+1))%q:
            return j
    return len(a)

def gram2(a,b):
    G=[]
    for i in range(len(a)):
        row=[a[i]*a[j]+b[i]*b[j]+(G[i-1][j-1] if i*j else 0) for j in range(len(a))]
        G.append(row)
    return G

def profile(M,p,k):
    # Remove a unit row and column over each of Z/p^a, divide remaining by p.
    q=p**k
    R=[row[:] for row in M]
    out=[]
    for r in range(k):
        while R:
            pivot=next(((i,j) for i,row in enumerate(R) for j,v in enumerate(row) if v%p),None)
            if pivot is None:break
            i,j=pivot
            a=R.pop(i)
            t=pow(a.pop(j),-1,q)
            a=[x*t%q for x in a]
            for h,b in enumerate(R):
                s=b.pop(j)
                if s:
                    R[h]=[(x-s*y)%q for x,y in zip(b,a)]
        out.append(len(R))
        q//=p
        R=[[u//p for u in row] for row in R]
    return tuple(out)

def rank(a,b,p):
    return len(a)-profile(gram2(a,b),p,1)[0]

def split(a,b,p,k):
    n=len(a)
    v=profile(gram2(a,b),p,k)
    w=[]
    for t in roots(p,k):
        M=[[(a[i+j+1-n] if i+j+1>=n else 0)-t*(b[i-j] if i>=j else 0)
            for j in range(n)] for i in range(n)]
        w.append(profile(M,p,k))
    for z,x,y in zip(v,*w):
        assert x+y==z and abs(x-y)<=1
    return v

def direct_series():
    # A=1 fixes every possible series quotient B/A; B0 ranges over 4 units.
    p=5
    width=6
    a=(1,)+(0,)*(width-1)
    expected={}
    for d in range(width):
        for c in itertools.product(range(p),repeat=d):
            w=(1,)+c
            if not w[-1] or len(gcd(w,w[::-1],p))>1:continue
            for t in roots(p,1):
                b=[]
                for j in range(width):
                    x=(w[d-j] if j<=d else 0)*pow(t,-1,p)
                    x-=sum(w[i]*b[j-i] for i in range(1,min(d,j)+1))
                    b.append(x%p)
                    if j>=d:
                        assert tuple(b) not in expected
                        expected[tuple(b)]=(d,t,w)
    counts=Counter()
    for j in range(1,width+1):
        for b in itertools.product(range(p),repeat=j):
            if b[0]==0: continue
            r=rank(a[:j],b,p)
            r0=rank(a[:j-1],b[:-1],p)
            assert (b in expected)==(r==r0)
            assert (b in expected)==(r<j and rank(a[:r],b[:r],p)==r)
            if b in expected:
                assert expected[b][0]==r
                counts['plateau']+=1
                if not r:counts['degree_zero']+=1
            counts['all']+=1
    print('all unit series quotients over F5, widths 1..6',dict(counts),flush=True)

def binary():
    p=5
    counts=Counter()
    for j in range(1,7):
        rows=[(1,)+s for s in itertools.product((1,-1),repeat=j-1)]
        for a,b in itertools.product(rows,repeat=2):
            v=split(a,b,p,3)
            r=j-v[0]
            r0=rank(a[:-1],b[:-1],p)
            padded=a+(0,)*(j-1),b+(0,)*(j-1)
            assert rank(*padded,p)>=j
            counts['padded_negative']+=1
            if r-r0==2: counts['rank_jump_2']+=1
            if r-r0==2 and r<j: counts['jump_2_still_singular']+=1
            if r!=r0: continue
            d=r
            good=[]
            for t in roots(p,1):
                w=candidate(a,b,t,d,p)
                if w and len(gcd(w,w[::-1],p))==1 and failure(a,b,t,w,p)==j:
                    good.append((t,w))
            [(t,w)]=good
            hits=0
            T=next(s for s in roots(p,2) if s%p==t)
            for c in itertools.product(range(5),repeat=d-1):
                W=(1,)+tuple(x+5*y for x,y in zip(w[1:-1],c))+(T,)
                bad=failure(a,b,T,W,25)
                if bad>=d:
                    counts['base_lift_width_d']+=1
                    if bad==d:counts['first_bad_eq_d']+=1
                    if d<bad<j:counts['first_bad_gt_d']+=1
                    hits+=bad==j
            assert hits==int(v[1]==j-d)
            counts['lift'+str(hits)]+=1
            # choose a subsequent sign that really fails
            X=a+(1,)*(j-d)
            Y=b+(1,)*(j-d)
            if failure(X,Y,t,w,p)>j: Y=b+(-1,)*(j-d)
            assert failure(X,Y,t,w,p)==j
            for i in range(d,len(X)+1):
                assert rank(X[:i],Y[:i],p)==d+2*max(0,i-j)
            counts['recovery']+=1
    assert counts['base_lift_width_d']==counts['recovery']
    print('normalized binary words, F5, widths 1..6',dict(counts),flush=True)

def synthetic():
    c=Counter()
    for p in [5,13,17,61]:
        t=roots(p,4)[1]
        for d in [1,3,6]:
            for e in [1,2,3]:
                for j in [d,d+1,d+4]:
                    a,b=[1]+[0]*(j+2),[1]+[0]*(j+2)
                    a[d],b[d]=t,-t
                    b[j]+=p**e
                    vals=split(a,b,p,4)
                    assert all((v==len(a)-d)==(k<=e) for k,v in enumerate(vals,1))
                    c[j-d]+=1
    print('powers through fourth level by first-failure delay',dict(c),flush=True)

def golay(a,b):
    return all(not sum(x*y+u*v for x,y,u,v in zip(a,a[k:],b,b[k:])) for k in range(1,len(a)))

def long_cases():
    raw=[json.loads(line) for line in open('records/words.jsonl')]
    sign=lambda s:tuple(1 if x=='+' else -1 for x in s)
    base=None
    tests=[]
    for n,d,p in [(10,4,5),(20,7,5),(26,8,13),(40,15,5)]:
        item=next(r for r in raw if r[0]==p and len(r[1])==d+1 and r[2]==n and len(r[3])==1)
        a,b=map(sign,item[-2])
        tests.append((a,b,p))
        if n==10:
            c,e=map(sign,item[-1])
            f=lambda x,y:sum((tuple(i*s for s in (x if i==j else y)) for i,j in zip(a,b)),())
            base=(f(a,c),f(b,e),5)
    tests.append(base)
    for a,b,p in tests:
        n=len(a)
        assert golay(a,b)
        data=[]
        for y in (b,b[::-1]):
            g=gcd(a,y,p)
            defect=len(gcd(g,g[::-1],p))-1
            d=n-len(g)
            vals=split(a[:-1],y[:-1],p,3)
            assert vals[0]==n-1-d
            assert (vals[1]==n-1-d)==(n==100 and not defect)
            assert vals[2]==0
            # Directly solve through p^2 in both orientations; the extra d zeros test the tail.
            x,z=a+(0,)*d,y+(0,)*d
            for k in [1,2]:
                u=[]
                for t in roots(p,k):
                    w=candidate(x,z,t,d,p**k)
                    if w is not None and failure(x,z,t,w,p**k)==n+d:
                        u.append(w)
                assert len(u)==int(k==1 or (n==100 and not defect))
            data.append((d,defect,vals))
        assert data[0][0]+data[1][0]+data[0][1]==n-1
        print('Golay n,p and both (degree,defect,b1..3)',n,p,data,flush=True)

if __name__=='__main__':
    if not __debug__: raise ValueError('Enable assertions')
    s=time.process_time()
    binary()
    synthetic()
    long_cases()
    direct_series()
    print('CPU seconds',time.process_time()-s)
