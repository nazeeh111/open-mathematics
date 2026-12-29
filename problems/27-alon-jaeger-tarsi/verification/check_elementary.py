"""Small finite tests for the direct argument and the equality criteria."""
from itertools import product, combinations
from collections import Counter
F=range(5)
G=range(1,5)

def dot(v,x):
    return sum(i*j for i,j in zip(v,x,strict=True))%5

def mul(A,x):
    return tuple(dot(row,x) for row in A)

def matrix(A,B):
    return tuple(tuple(dot(row,col) for col in zip(*B)) for row in A)

def inv(A):
    n=len(A)
    eye=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))
    m=[list(x+y) for x,y in zip(A,eye)]
    for j in range(n):
        i=next(t for t in range(j,n) if m[t][j])
        m[j],m[i]=m[i],m[j]
        k=pow(m[j][j],-1,5)
        m[j]=[x*k%5 for x in m[j]]
        for i in range(n):
            if i!=j:
                m[i]=[(u-m[i][j]*v)%5 for u,v in zip(m[i],m[j])]
    B=tuple(tuple(r[n:]) for r in m)
    assert matrix(A,B)==matrix(B,A)==eye
    return B

# Translate by a and write target c=b-Aa.
def masks(A):
    hits=[[0]*5 for _ in A]
    for j,z in enumerate(product(G,repeat=len(A))):
        for row,q in zip(hits,mul(A,z),strict=True):
            row[q] |= 1<<j
    return hits

def pair_tests(n):
    normals=[v for v in product(F,repeat=n) if next((x for x in v if x),0)==1]
    grid=list(product(G,repeat=n))
    size=4**(n-1)
    tests=[]
    for v in normals:
        for c in F:
            hit={x for x in grid if dot(v,x)==c}
            support={i for i,t in enumerate(v) if t}
            assert (len(hit)==size)==((len(support)==1 and c!=0) or
                                      (len(support)==2 and c==0))
            if len(support)>=3:
                assert 64*len(hit)<=13*len(grid)
            tests.append((v,c,hit,support))
    count=boundary=0
    for (v,c,H,S),(u,d,K,T) in combinations(tests,2):
        if v==u: continue
        count+=1
        survivors=set(grid)-H-K
        assert len(survivors)>=2*size
        assert (len(survivors)==2*size)==(S==T and len(S)==2 and c==d==0)
        if len(survivors)==2*size:
            boundary+=1
            if n==2:
                assert all(len({dot(w,x) for x in survivors})>1 for w in normals)
    print('pair tests, dimension, independent pairs, equalities', n,count,boundary)

def row_tests():
    # Input coordinates k,l last; all second rows scaled to make the k coefficient 1.
    rec=Counter()
    for r,t in [((1,0),0),((1,0),1),((1,1),0),((1,1),1)]:
        S=[(x,y) for x,y in product(G,repeat=2) if dot(r,(x,y))!=t]
        U=16*len(S)
        assert U>=192
        for p,q,delta,c in product(F,F,G,F):
            D=H=J=0
            for x,y in S:
                R=(p*x+q*y-c)%5
                for k,l in product(G,repeat=2):
                    D+=(R+k+delta*l)%5==0
                    H+=(R+delta*l)%5==0
                    J+=R==0
            assert 4*D+H==4*H+J==U
            if p or q:
                assert J<=64 and H>=32 and 4*D+32<=U
            assert (H==0)==(p==q==c==0)
            rec[U,H]+=1
    print('row tests',sum(rec.values()),'U=192 and H=32',rec[192,32])

def testing(A):
    B=inv(A)
    M=masks(A)
    N=masks(B)
    every=(1<<256)-1
    def keep(U,c):
        v=0
        for row,k in zip(U,c): v |= row[k]
        return 256-v.bit_count()
    hist=Counter()
    for c in product(F,repeat=4):
        W=keep(M,c)
        assert W==keep(N, tuple(-x%5 for x in mul(B,c)))
        hist[W]+=1
    return B,M,hist

def dense(A):
    B,M,hist=testing(A)
    assert all(row.count(0)<=1 for row in (*A,*B))
    stats=[]
    for c in product(F,repeat=4):
        hits=[r[t] for r,t in zip(M,c)]
        singles=sum(m.bit_count() for m in hits)
        pairs=[(s&t).bit_count() for s,t in combinations(hits,2)]
        allfour=(hits[0]&hits[1]&hits[2]&hits[3]).bit_count()
        W=256-(hits[0]|hits[1]|hits[2]|hits[3]).bit_count()
        assert singles<=208 and allfour<=1 and min(pairs)>=8
        assert 3*W >= 3*256+2*sum(pairs)-3*singles-3*allfour
        assert W>=79
        stats.append((singles,2*sum(pairs),allfour))
    print('dense matrix, targets, min kept, min pair incidence, all-four cases',
          sum(hist.values()),min(hist),min(y for x,y,z in stats),sum(z for x,y,z in stats))

def sparse():
    A=((1,1,0,0),(0,0,1,1),(1,2,1,2),(1,3,2,1))
    B,M,hist=testing(A)
    assert min(hist)>=72
    F0,F1,F2,F3=[row[0] for row in M]
    print('sparse matrix, targets, min kept, zero shift first, failures, kept',sum(hist.values()),
          min(hist),256-F0.bit_count(),[(s&~F0).bit_count() for s in [F1,F2,F3]],
          256-(F0|F1|F2|F3).bit_count())

def direct():
    A=((1,1,0,0),(1,4,0,0),(0,0,1,1),(0,0,1,4))
    B,M,hist=testing(A)
    assert min(hist)==64 and hist[64]==1
    for n in range(1,9):
        a=tuple((2*i+3)%5 for i in range(n))
        def apply(x):
            out=[]
            for j in range(0,n-1,2):
                out.extend(((x[j]+x[j+1])%5,(x[j]-x[j+1])%5))
            if n%2: out.append(x[-1])
            return out
        b=apply(a)
        if n%2: b[-1]=(b[-1]+1)%5
        keep=after=0
        for z in product(G,repeat=n):
            x=tuple((u+v)%5 for u,v in zip(a,z))
            if any(y==w for y,w in zip(apply(x),b)): continue
            keep+=1
            after+=z[0]!=2 if n==1 else (z[1]-2*z[0])%5!=0
        assert (keep,after)==[(3,2),(8,4),(24,12),(64,32),(192,96),
             (512,256),(1536,768),(4096,2048)][n-1]
        print('translated block',n,keep,after)

for m in (2,3): pair_tests(m)
row_tests()
for r in range(5):
    diff=3*(r==0)+3*r+3*(r==4)-3-r*(r-1)
    assert diff == (0,0,1,0,0)[r]
dense(((3,2,2,2),(2,3,2,2),(2,2,3,2),(2,2,2,3)))
dense(((0,1,1,1),(4,0,1,4),(4,4,0,1),(4,1,4,0)))
sparse()
direct()
