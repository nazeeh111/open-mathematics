"""Exact checks of the gap above the ordinary minima in Appendix E.

For each labelled example, examine every subset of normals, exhibit two
bases and change coordinates to the original invertible-matrix problem.
Recount on all 4^n allowed inputs, independently of the fiber calculations.
"""
from collections import Counter
from itertools import combinations, product

F=range(5)
T=range(1,5)
N=(1,3,8,24,64,192,512,1536,4096)
M=(1,4,12,32,96,256,768,2048)


def rows(text):
    return [tuple(map(int,row)) for row in text.split()]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))%5


def field_rank(vectors):
    """Rank by row elimination in the original coordinates."""
    basis={}
    for v in vectors:
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j]=tuple(i*pow(v[j],-1,5)%5 for i in v)
                break
            v=tuple((x-y*v[j])%5 for x,y in zip(v,basis[j],strict=True))
    return len(basis)


def profile(A,caps):
    # Enumerate subsets by increasing original position, extending an echelon basis.
    n=len(A[0])
    assert len(A)==2*n
    full=(1<<len(A))-1
    sizes=[0]*(n+1)
    pivots=set()
    split=None

    def extend(i,basis,mask,size):
        nonlocal split
        r=len(basis)
        if size>caps[r]:
            raise ArithmeticError("cap")
        sizes[r]=max(sizes[r],size)
        if i==len(A):
            if r==size==n:
                if (mask^full) in pivots:
                    split=mask
                pivots.add(mask)
            return
        v=A[i]
        for k,w in basis:
            if v[k]:
                t=v[k]
                v=tuple((a-t*b)%5 for a,b in zip(v,w))
        if any(v):
            k=next(j for j,a in enumerate(v) if a)
            u=pow(v[k],-1,5)
            ext=basis+((k,tuple(a*u%5 for a in v)),)
        else:
            ext=basis
        extend(i+1,ext,mask|(1<<i),size+1)
        extend(i+1,basis,mask,size)
    try:
        extend(0,(),0,0)
    except ArithmeticError:
        return None
    assert split is not None
    return sizes,[j for j in range(len(A)) if (split>>j)&1]


def ordinary(A,c,split):
    # Make the first basis coordinate forms and count on 4^n inputs.
    n=len(A[0])
    rows=[list(A[i]) for i in split]+[list(A[i]) for i in range(2*n) if i not in split]
    a=[c[i] for i in split]
    b=[c[i] for i in range(2*n) if i not in split]
    for j in range(n):
        k=next(i for i in range(j,n) if rows[j][i])
        for v in rows:
            v[k],v[j]=v[j],v[k]
        inv=pow(rows[j][j],-1,5)
        for v in rows:
            v[j]=v[j]*inv%5
        for k,t in enumerate(rows[j]):
            if k!=j and t:
                for v in rows:
                    v[k]=(v[k]-t*v[j])%5
    eye=[[int(i==j) for i in range(n)] for j in range(n)]
    assert rows[:n]==eye
    C=rows[n:]
    assert field_rank(C)==n
    assert all([dot(u,[A[i][j] for i in split]) for j in range(n)]==list(v)
               for u,v in zip(C,[A[i] for i in range(2*n) if i not in split]))
    return sum(all(dot(x,v)!=t for v,t in zip(C,b))
               for x in product(*(tuple(y for y in F if y!=z) for z in a)))


def triangle(n):

    tri=[(1,0),(0,1),(1,4)]
    caps=[0]+[2*j-1 for j in range(1,n)]+[2*n]
    caps[-2]-=1
    entries = {6: "123101 141103 304340 001424 203203 234142 333344 444122 013310",
               8: "44224103 33132202 30144410 01223311 10320042 14101344 13443232 "
                  "40422140 40310300 24440323 23213403 02304242 10432111"}
    outer=rows(entries[n])
    A=[f+(0,)*(n-2) for f in tri]+outer
    hit=profile(A,caps)
    assert hit and field_rank(outer) == n
    y0=(1,2)
    c=[0,0,0]+[dot(y0,v[:2]) for v in outer]
    counts={}
    # Precompute outside evaluation masks for every offset.
    pts=list(product(F,repeat=n-2))
    masks=[]
    for v in outer:
        m=[0]*5
        for j,z in enumerate(pts):
            m[dot(v[2:],z)] |= 1<<j
        masks.append(m)
    for y in product(F,repeat=2):
        mask=(1<<len(pts))-1
        for v,t,m in zip(outer,c[3:],masks):
            mask &= ~m[(t-dot(y,v[:2]))%5]
        counts[y]=mask.bit_count()
    total=sum(w for (i,j),w in counts.items() if i*j and i!=j)
    assert total==ordinary(A,c,hit[1])
    K,M,R={6:(48,256,32),8:(384,2048,256)}[n]
    for v in tri:
        ys=[y for y in counts if dot(y,v)==dot(y0,v) and y!=y0]
        assert len(ys)==4 and len(set(counts[y] for y in ys))==1
        C=counts[y0]
        T=counts[ys[0]]
        assert sum(i*j!=0 and i!=j for i,j in ys)==2
        assert C+4*T>=M and C>=R and total>=C+2*T+9*K>=9*8**(n//2-1)
        print('Triangle',n,hit[0],v,C,T,total)


def twelve():
    inside=[]
    for i in [0,2,4]:
        for a,b,z in [(1,0,0),(0,1,0),(1,1,1),(1,4,2)]:
            inside.append((0,)*i+(a,b)+(0,)*(4-i)+(z,0))
    outside=rows("00000001 00000011 04113331 33211421")
    A=inside+outside
    hit=profile(A,[0,1,2,4,6,8,10,12,16])
    assert hit
    counts=[]
    total=0
    coinc=[0]*6
    for s in F:
        w=0
        for z in product([1,2,3,4],repeat=6):
            u=z+(s,0)  # evaluate the offsets at last coordinate zero
            if not all(dot(u,v) for v in inside):
                continue
            w+=1
            vals=[dot(u,v) for v in outside]
            total+=5-len(set(vals))
            for j,(p,q) in enumerate([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]):
                coinc[j]+=int(vals[p]==vals[q])
        counts.append(w)
    assert counts==[512]+[1331]*4 and min(coinc)==512
    assert total==ordinary(A,[0]*16,hit[1])
    print('Twelve',hit[0],counts,coinc,total)


def eleven(example,expected):
    # Each digit string encodes 4 coefficients on the common fiber,
    # 3 on the space of differences, and one forbidden scalar.
    entries=rows(example)
    inside=[(r[:4],r[4:7],r[7]) for r in entries]
    outside=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(4,4,4)]
    A=[d+v+(0,) for d,v,t in inside]+[(0,0,0,0)+tuple(-x%5 for x in w)+(1,) for w in outside]
    c=[t for d,v,t in inside]
    hit=profile(A,[0,1,2,4,6,8,10,11,16])
    assert hit
    assert field_rank(A[-5:])==4
    print('Eleven inside, maximum sizes by rank',hit[0])
    masks={}
    for d,v,t in inside:
        if d not in masks:
            m=[0]*5
            for j,z in enumerate(product(F,repeat=4)):
                m[dot(d,z)] |= 1<<j
            masks[d]=m
    double=total=ct=0
    pairs=Counter()
    coincidence=0
    all_inside={}
    for y in product(F,repeat=3):
        w=[dot(v,y) for v in outside]
        assert sum(w)%5==0
        mask=(1<<625)-1
        for d,v,t in inside:
            mask &= ~masks[d][(t-dot(v,y))%5]
        assign=mask.bit_count()
        all_inside[y]=assign
        typ=sorted(Counter(w).values())
        if typ==[5]:
            coincidence+=assign
            assert y==(0,0,0)
        if typ==[1,2,2]:
            ct+=1
            double+=assign

        total+=assign*(5-len(typ))
        for i,j in combinations(range(5),2):
            if w[i]==w[j]:
                pairs[i,j]+=assign
    assert len(pairs)==10 and min(pairs.values())>=768
    assert ct==60 and 0<coincidence<=176
    assert 3*total==2*sum(pairs.values())+2*double-8*coincidence
    print('inside total, minimum pair, T, double, final count',sum(all_inside.values()),min(pairs.values()),coincidence,double,total)
    assert (coincidence,total)==expected
    assert total==ordinary(A,c+[0]*5,hit[1])
    assert total>=4608
    assert 3*total >= 2*10*768-8*176

def direct_three():
    grid=list(product(T,repeat=3))
    lines={}
    for v in product(F,repeat=3):
        if next((x for x in v if x),0)!=1:
            continue
        lines[v]=[sum(1<<i for i,x in enumerate(grid) if dot(v,x)==c) for c in F]
    ctr=Counter()
    for u,v in combinations(lines,2):
        for t,s in product(F,repeat=2):
            count=64-(lines[u][t]|lines[v][s]).bit_count()
            ctr[count]+=1
            if count<36:
                assert count==32 and t==s==0 and sum(bool(x) for x in u)==2
                assert [bool(x) for x in u]==[bool(x) for x in v]
    print('Two independent plane tests on three variables',sorted(ctr.items()))
    assert set(ctr).isdisjoint({33,34,35})
    # Two extra directions in a punctured four-grid each remove at least 48.
    pts=list(product(T,repeat=4))
    counts=Counter()
    failures=[]
    for v in normals(4):
        if sum(bool(a) for a in v)<2:
            continue
        c=Counter(dot(v,x) for x in pts)
        failures.append([sum(1<<i for i,x in enumerate(pts) if dot(v,x)==a) for a in F])
        for a in F:
            counts[c[a]]+=1
    assert min(counts)==48
    both=Counter(256-(x|y).bit_count() for a,b in combinations(failures,2)
                 for x,y in product(a,b))
    assert max(both)==176 and both[176]==480 and sum(both.values())==286900
    print('Two more tests in rank four, maximum passing',max(both),
          'attained',both[176],'of',sum(both.values()))
    print('Four-variable noncoordinate hyperplane failures',sorted(counts.items()))

def normals(n):
    for v in product(F,repeat=n):
        if next((x for x in v if x),0)==1:
            yield v

def logical_bounds():
    for s in range(2,8):
        values=[N[j]*M[s-j] for j in range(1,s)]
        print('Nonstrict',s,values,'min',min(values))
        assert min(values)>=M[s]
    for n in [6,8]:
        k=N[n-1]//4
        c=N[n-2]//2
        b=M[n-1]//2+c//2+9*k
        print('Triangle bound',n,b)
        assert b==9*N[n]//8
    branches=[8*576,512+4*11**3,(20*768+3*2560)//5,(20*768-8*176)//3,5002]
    assert min(branches)==4608
    print('Other eight bounds',branches)



if __name__=='__main__':
    logical_bounds()
    direct_three()
    for n in (6,8):
        triangle(n)
    twelve()
    eleven("10003040 10003400 11111210 11111030 12433100 12430300 "
           "13420100 13424040 14142140 14141000 00013310",(160,11696))
    eleven("10003220 10004130 01003430 01004230 00101040 11113210 "
           "43123400 42132010 14144100 00011220 00004241",(96,10702))
