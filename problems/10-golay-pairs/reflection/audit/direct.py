"""Solve the ordinary edge equations directly from the occupied sites."""
from fractions import Fraction as F
from itertools import product
from collections import Counter

if not __debug__:
    raise RuntimeError('Use ordinary Python with assertions enabled')


def affine(cols, b):
    # Solve XOR of a subset of columns = b, retaining the whole kernel.
    basis, null = {}, []
    for i, v in enumerate(cols):
        w = 1 << i
        while v:
            h = v.bit_length()-1
            if h not in basis:
                basis[h]=(v,w)
                break
            x,y=basis[h]
            v ^= x
            w ^= y
        if not v:
            null.append(w)
    sol=0
    while b:
        h=b.bit_length()-1
        if h not in basis:
            return
        x,y=basis[h]
        b ^= x
        sol ^= y
    sols=[sol]
    for z in null:
        sols += [x^z for x in sols]
    yield from sols

def allsupports(m):
    N=2*m-1
    dist=[[1 << abs(i-j) for j in range(N+1)] for i in range(N+1)]
    for starts in product((0,1),repeat=m-1):
        occ=[0]+[N-i if flip else i for i,flip in enumerate(starts,1)]
        # Lag parity contributions. b_0 = 0, and each pair adds
        # 1+b_i+b_j, exactly the indicator that its endpoints share a row.
        base=0
        cols=[0]*m
        for i,x in enumerate(occ):
            d=dist[x]
            for j in range(i):
                k=d[occ[j]]
                base ^= k
                cols[i] ^= k
                cols[j] ^= k
        for mask in affine(cols[1:],base):
            A={x for i,x in enumerate(occ) if not ((mask<<1)>>i & 1)}
            R=set(occ)-A
            s=min(R)
            t=N-max(R)
            L=max(A)
            B={x-s for x in R}
            assert max(B)==L and s!=t and 0<s<m and 0<t<m
            yield A,B,s,t,L

def direct_lags(a,b):
    return [sum(x*y for row in (a,b) for x,y in zip(row,row[k:])) for k in range(1,len(a))]

def signings(A,B,s,N):
    a=sorted(A)
    b=sorted(x+s for x in B)
    for bits in product((-1,1),repeat=len(a)+len(b)-2):
        rows=[]
        for support,signs in [(a,bits[:len(a)-1]),(b,bits[len(a)-1:])]:
            row=[0]*(N+1)
            for i,v in zip(support,(1,)+signs):
                row[i]=v
            rows.append(row)
        if any(direct_lags(*rows)):
            continue
        for e,f in product((-1,1),repeat=2):
            yield [e*x for x in rows[0]],[f*x for x in rows[1]]

def check_binary(a,b):
    N=len(a)-1
    C=[x+y for x,y in zip(a,b[::-1])]
    E=[x-y for x,y in zip(b,a[::-1])]
    X=[x+y for x,y in zip(C,E)]
    Y=[x-y for x,y in zip(C,E)]
    assert set(X+Y)<={-1,1} and not any(direct_lags(X,Y))
    C=[F(c*C[0]) for c in C]
    E=[F(e*X[0]) for e in E]
    params=[]
    for j in range(N):
        r=E[1]
        params.append(r)
        C,E=([ (c+r*e)/(1+r*r) for c,e in zip(C,E[1:]) ],
             [ (e-r*c)/(1+r*r) for c,e in zip(C,E[1:]) ])
    assert C==[1] and E==[0]
    return (sum(t.denominator%2 == 0 for t in params),
            sum((t.denominator & -t.denominator).bit_length()-1 for t in params),
            sum(abs(t.numerator)%2 * (t.denominator%2) for t in params))

def small(m):
    N=2*m-1
    recs, signs, diffs = Counter(), Counter(), Counter()
    for A,B,s,t,L in allsupports(m):
        recs['all']+=1
        W=A^B^{L-x for x in A}^{L-x for x in B}
        if s<t:
            recs['W'+str(len(W))]+=1
        for h in range(-L,L+1):
            k=len(A^{x+h for x in B})
            if k in (3,5) and k<m:
                diffs[k]+=1
        if s<t and len(W) in (2,4) and m<=13:
            for a,b in signings(A,B,s,N):
                signs[s,t,L,len(W),check_binary(a,b)]+=1
    assert recs['all']=={5:4, 9:4, 13:18, 17:22}[m]
    assert signs==({(3,12,10,4,(3,3,7)):8} if m==13 else {})
    print('m',m,'supports',dict(recs),'shifted',dict(diffs),'signed',dict(signs),flush=True)

def parity_sign_obstruction(A,B,lags):
    cols=[0]*(len(A)+len(B))
    rhs=0
    for i,k in enumerate(lags):
        edgecount=0
        for row,offset in ((A,0),(B,len(A))):
            ids={x:j+offset for j,x in enumerate(sorted(row))}
            for x in row:
                if x+k in row:
                    edgecount+=1
                    cols[ids[x]] ^= 1<<i
                    cols[ids[x+k]] ^= 1<<i
        assert edgecount%2 == 0
        rhs |= ((edgecount//2)%2)<<i
    # Only need inconsistency, so avoid materializing any kernel.
    basis={}
    for v in cols+[rhs]:
        while v:
            k=v.bit_length()
            if k not in basis:
                basis[k]=v
                break
            v ^= basis[k]
    return bool(v)

def family(c):
    T=12*c
    I=set(range(0,T,12))
    H=I|{T+10+x for x in I}
    G={x+d for x in H for d in [0,1,5]}
    A=G|{T,T+1,T+2}
    B=G|{T+1,T+3}
    S={x+5 for x in I}
    P={x+1 for x in I if x}|{T+1}
    table={1:(H|{T,T+1},H),T-6:(S-{5},S-{5}),T+1:({0,1,T+2},{0}),
           T+2:(P|{0},P|{1}),T+3:((I-{0})|{T},I),T+5:(S,S),
           2*T-6:({5},{5}),2*T+3:({0},{0})}
    for k,ends in table.items():
        for row,x in zip((A,B),ends):
            assert {i for i in row if i+k in row}==x
    assert parity_sign_obstruction(A,B,table)
    if c<=10:
        assert all(sum(i+k in row for row in (A,B) for i in row)%2==0 for k in range(1,2*T+4))
    N=2*T+9
    assert len(A)+len(B)==T+5
    assert A|{i+2 for i in B}|{N-i for i in A}|{N-2-i for i in B}==set(range(N+1))

if __name__=='__main__':
    for c in [*range(1,101),500,1000]:
        family(c)
    print('family exact table + parity contradiction c=1..100,500,1000',flush=True)
    for m in [5,9,13,17]:
        small(m)
