"""Checks for multiplication of folded units, using only integer arithmetic."""
from collections import Counter
from math import gcd, prod


def factors(n):
    out = {}
    t = 2
    while t*t <= n:
        while n%t==0:
            out[t]=out.get(t,0)+1
            n//=t
        t += 1
    if n>1:
        out[n]=1
    return out


def phi(F):
    return prod((p-1)*p**(a-1) for p,a in F.items())


def reps(N):
    return [i for i in range(1,(N+1)//2) if gcd(i,N)==1]


def fold(N,x):
    return min(x%N,-x%N)


def distances(N):
    H = reps(N)
    ranks = {v:i for i,v in enumerate(H)}
    def d(g):
        return sum(abs(i-ranks[fold(N,g*x)]) for i,x in enumerate(H))
    return {g:d(g) for g in H}


def exceptions():
    records=[]
    for N in range(5,33300,2):
        F=factors(N)
        n=phi(F)//2
        if n<4 or N in F or 3 in F and N//3 in F:
            continue
        rep=max((p for p,a in F.items() if a>1), default=0)
        ell=rep or max(F)
        M=N//ell
        assert M>3
        m=phi(factors(M))//2
        h=ell if rep else ell-1
        assert m*h==n and 4*m*m>=M
        # 1/m + 6v/h > 2/3, with 4v = 1 or 4.
        if 6*h+9*(1 if rep else 4)*m<=4*n:
            continue
        D=distances(N)
        K=[g for g in D if g%M in (1,M-1)]
        assert len(K)==h
        excess=9*sum(D[g] for g in K)-3*(h-1)*n*(n+1)-(n-1)**2-3
        records.append((excess,N))
    assert [N for e,N in records] == [
        25,27,35,45,55,65,77,85,91,95,105,115,119,143,145,155,165,195,231,385]
    assert min(records)==(20,35)
    print(len(records),"exceptions, minimum strict margin and modulus",min(records))


def testmod(N):
    F=factors(N)
    H=reps(N)
    n=len(H)
    assert 2*n == phi(F)
    if n<2:
        return
    D=distances(N)
    assert 3*sum(D.values())==n*(n*n-1) and D[1]==0
    nineI=3*n*sum(abs(3*d-n*(n+1)) for g,d in D.items() if g!=1)//2
    if N in F or (N%2==0 and N//2 in F):
        assert not nineI
    elif n>=4:
        assert nineI>=n*((n-1)**2+3)
        eq=N in (16,20) or any(N%k==0 and N//k in F and N//k>=5
                               and N//k%3==2 for k in (3,6))
        assert eq==(nineI==n*((n-1)**2+3))
    if N%4==0 and n>=4:
        assert 2*D[N//2-1]==n*n
    if N%4==2:
        M=N//2
        D0=distances(M)
        assert all(D[g]==D0[fold(M,g)] for g in H)
    if N%3==0 and N//3 in F and N//3>=5:
        p=N//3
        assert nineI==(n**3 if p%3==1 else n*((n-1)**2+3))
        b=p//3
        for c in range(2,p):
            overlap=sum(1<=x*c%p<=b for x in range(1,b+1))
            assert 2*overlap<=b
            if c<p-1:
                g=next(i for i in H if (i if i%3==1 else -i)%p==c)
                assert 3*D[g]-n*p==n-6*b+6*overlap
    if N%2:
        for ell in F:
            M=N//ell
            if M<=3:
                continue
            m=len(reps(M))
            h=n//m
            K=[g for g in H if fold(M,g)==1]
            assert len(K)==h
            counts=dict.fromkeys(reps(M),0)
            total=0
            for s,x in enumerate(H[:-1],1):
                counts[fold(M,x)]+=1
                assert max(counts.values())-min(counts.values())<=1+(M%ell!=0)
                total+=2*sum(v*(h-v) for v in counts.values())
            assert total==sum(D[g] for g in K)

    # Scale every c_d by N^2.
    def C(d):
        return prod(-p for p in factors(d))*(N//d)**2
    c={d:C(d) for d in range(1,N+1) if N%d==0}
    minus=lambda g:c[N//gcd(N,g-1)]
    B=lambda g:minus(g)+minus(-g)
    U=H+[N-x for x in H]
    assert sum(minus(g) for g in U)==N*2**len(F)
    assert sum(abs(minus(g)) for g in U)==N*prod(2*p**a-2 for p,a in F.items())
    scales={g:B(g) for g in U}
    for e in range(1,min(2*n,18),2):
        if gcd(e,n)==1:
            assert all(scales[pow(g,e,N)]==scales[g] for g in U)
    rank={x:i for i,x in enumerate(H)}
    delta=[N*i-2*n*x for i,x in enumerate(H)]
    # L(g) multiplied by nN.
    L={}
    for g in H:
        im=[fold(N,x*g) for x in H]
        raw=2*sum(abs(x-y) for x,y in zip(H,im))
        assert 3*N*raw==n*(N*N+c[N//gcd(N,2)]-B(g))
        L[g]=sum(t*((x>y)-(x<y)) for t,x,y in zip(delta,H,im))
        assert all(rank[y]==i or (rank[y]>i)==(y>x) for i,(x,y) in enumerate(zip(H,im)))
    for g in H:
        inv=fold(N,pow(g,-1,N))
        assert 3*N*N*D[g]==n*n*(N*N+c[N//gcd(N,2)]-B(g))+3*N*(L[g]+L[inv])


def mixed(N):
    H=reps(N)
    n=len(H)
    rank={x:i for i,x in enumerate(H)}
    squares={fold(N,s*s) for s in H}
    e={s:-1 if s in squares else 1 for s in H}
    P={r:[rank[fold(N,s*pow(r,e[s],N))] for s in H] for r in H}
    assert all(sorted(v)==list(range(n)) for v in P.values())
    assert all(sorted(v)==list(range(n)) for v in zip(*P.values()))
    D=distances(N)
    for g in H:
        mean=sum(abs(x-y) for r in H for x,y in zip(P[r],P[fold(N,g*r)]))
        assert mean==sum(D[fold(N,pow(g,e[s],N))] for s in H)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    exceptions()
    for N in range(3,180):
        testmod(N)
    for N in (231,255,267,275,345,385,534,690,1155):
        testmod(N)
    print("Unit lists, powers, overlaps, cut counts and divisor identities passed.")
    for N in (15,16,20,24,25,27,33,35,44,45,66,165,267,345):
        mixed(N)
    print("Row averages of mixed powers passed, including order 88.")
