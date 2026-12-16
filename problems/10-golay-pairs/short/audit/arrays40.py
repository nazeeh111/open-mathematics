"""Count review. Build the seed classes from raw rows and test 2-dimensional lags."""
from collections import defaultdict
from itertools import product

def ac(x):
    return tuple(sum(a*b for a,b in zip(x, x[j:])) for j in range(1,len(x)))

def binary(F):
    x,y = F
    return (set(x+y) <= {-1,1} and len(x)==len(y)
            and ac(x) == tuple(-c for c in ac(y)))

def seeds():
    bins=defaultdict(list)
    for x in product((-1,1),repeat=10):
        bins[ac(x)].append(x)
    for s,b in list(bins.items()):
        yield from product(b,bins[tuple(-a for a in s)])

def half(F):
    x,y=F
    return (tuple((a-b)//2 for a,b in zip(x,y[::-1])),
            tuple((b+a)//2 for b,a in zip(y,x[::-1])))

def coeff(a,b,k):
    return sum(a[i]*b[k-i] for i in range(max(0,k-len(b)+1),min(k+1,len(a))))

def normalized(seed):
    u,v=half(seed)
    left,right=[i for i,c in enumerate(u) if c][::4]
    u,v=u[left:right+1],v[left:right+1]
    if sum(a*b==u[0]*v[0] for a,b in zip(u,v))==2:
        u,v=tuple(-a for a in v[::-1]),u[::-1]
    A,B=tuple(a*u[0] for a in u),tuple(b*u[0] for b in v)
    X,Y=seed
    w=len(A)-1
    C={i-w:coeff(A[::-1],X,i)+coeff(B[::-1],Y,i) for i in range(w+10)}
    D={i:coeff(A,Y,i)-coeff(B,X,i) for i in range(w+10)}
    [(s,c)]=[(i,c) for i,c in C.items() if c]
    [(t,d)]=[(i,d) for i,d in D.items() if d]
    assert abs(c)==abs(d)==10
    return (A,B),(s,t),(c//10,d//10)

def arrays(P,Q,h,l):
    for a in range(1-h,h):
        for b in range(1-l,l):
            if a or b:
                lag=0
                for i in range(h):
                    for j in range(l):
                        if 0<=i+a<h and 0<=j+b<l:
                            s=i+h*j
                            t=i+a+h*(j+b)
                            lag+=P[s]*P[t]+Q[s]*Q[t]
                if lag:
                    return False
    return True

def lift(H,sites,h,P,Q):
    A,B=H
    s,t=sites
    X,Y=[0]*40,[0]*40
    for k,(c,d) in enumerate(zip(P,Q)):
        off=k%h+10*h*(k//h)
        for j,(a,b) in enumerate(zip(A,B)):
            if a or b:
                i=off+h*(s+j)
                r=off+h*(t-j)
                assert 0<=i<40 and 0<=r<40
                assert i!=r and X[i]==X[r]==0
                X[i],Y[i],X[r],Y[r]=a*c,b*c,-b*d,a*d
    assert set(X+Y)<={1,-1}
    return tuple(X),tuple(Y)

def congruent(F,S,h):
    X,Y=F
    a,b=S
    for k in range(len(X)+9*h):
        z=0
        for j in range(max(0,(k+1-len(X)+h-1)//h),min(10,1+k//h)):
            z+=X[k-h*j]*b[j]-Y[k-h*j]*a[j]
        if z%5:
            return False
    return True

classes=defaultdict(dict)
sites={}
for seed in seeds():
    H,st,signs=normalized(seed)
    assert st==sites.setdefault(H,st) and signs not in classes[H]
    classes[H][signs]=seed
assert len(classes)==32 and all(len(ss)==4 for ss in classes.values())
print("Seed quotient sites (C,D)",sorted(set(sites.values())))
rows=list(product((-1,1),repeat=4))
seen=set()
for h in (1,2,4):
    count=0
    for P,Q in product(rows,repeat=2):
        valid=arrays(P,Q,h,4//h)
        count+=valid
        for H,seeds_for_H in classes.items():
            F=lift(H,sites[H],h,P,Q)
            assert binary(F)==valid
            if valid:
                assert F not in seen
                seen.add(F)
                # One representative per class suffices for exclusion.
                for a in (1,2,4):
                    for K,by_sign in classes.items():
                        if a==h and K==H:
                            assert all(congruent(F,S,a) for S in by_sign.values())
                        else:
                            assert not congruent(F,next(iter(by_sign.values())),a)
    print("h",h,"array pairs",count,"distinct valid outputs",count*len(classes))
print("Length 40 distinct checked outputs",len(seen))
x=tuple(1 if c=="+" else -1 for c in "+++++-+--+")
y=tuple(1 if c=="+" else -1 for c in "++--+++-+-")
F=x+y,x+tuple(-a for a in y)
assert binary((x,y)) and binary(F)
a,b=half(F)
assert sum(v*v for v in a+b)==20
assert [coeff(F[0],b,k)-coeff(F[1],a,k) for k in range(39)]==[0]*19+[20]+[0]*19
print("Length 20 displayed example, U energy 20 and determinant 20 z^19")

