"""Generate the columns from the outside in and recover the rotations by power series."""
from fractions import Fraction
from itertools import product
from collections import Counter

signs = (-1,1)
basis = ((1,0),(-1,0),(0,1),(0,-1))

def reference(n):
    """Normalized signed 2-vectors v_j=(C_j,E_j) via outer pairs.
    In lag n-1-k, each dot product is odd iff its vectors use the same axis.
    Mod 2 the lag requires an even number of same-axis terms. If e_i in {+1,-1}
    names the axis, prod_{i=0..k} e_i e_{n-1-k+i} = (-1)^(k+1).
    Dividing by the k-1 instance gives e_k e_{n-1-k}=-1.
    """
    if n==1:
        yield ((1,0),)
        return
    if n%2: return
    w=[None]*n
    def lag(j):
        return sum(w[i][0]*w[i+j][0] + w[i][1]*w[i+j][1] for i in range(n-j))
    def rec(k):
        if k==n//2:
            if all(lag(j)==0 for j in range(n//2-1,0,-1)):
                x=[a+b for a,b in w]
                y=[a-b for a,b in w]
                assert x[0]==y[0]==1 and all(abs(a)==1 for a in x+y)
                assert all(sum(x[i]*x[i+j]+y[i]*y[i+j] for i in range(n-j))==0 for j in range(1,n))
                yield tuple(w)
            return
        for a,b in (basis if k else ((1,0),)):
            w[k]=(a,b)
            for t in signs:
                w[n-1-k]=(-t*b,t*a)
                if lag(n-1-k)==0: yield from rec(k+1)
    yield from rec(0)

def exhaustive(n):
    # Compile in this folder using cc -O3 outer.c -o outer
    if n==1 or n%2:
        yield from reference(n)
        return
    import subprocess
    rows=subprocess.check_output(['./outer',str(n)],text=True).splitlines()
    ws=[tuple(basis[ord(c)-65] for c in row) for row in rows]
    if n<=10: assert set(ws)==set(reference(n))
    for w in ws:
        assert len(w)==n and w[0]==(1,0)
        x=[a+b for a,b in w]
        y=[a-b for a,b in w]
        assert all(sum(x[i]*x[i+j]+y[i]*y[i+j] for i in range(n-j))==0 for j in range(1,n))
        yield w

def quotient(numer,denom):
    out=[]
    for i,v in enumerate(numer):
        out.append((v-sum(denom[i-j]*out[j] for j in range(i)))/denom[0])
    return out

def nonzero(w):
    """Via truncated power series rho=E/C, rho_next=(rho/z-t)/(1+t*rho/z)."""
    a,b=zip(*w)
    rho=quotient(list(map(Fraction,b)),list(map(Fraction,a)))
    ans=[]; delay=0
    while len(rho)>1:
        assert rho[0]==0
        delay+=1
        t=rho[1]
        if t:
            ans.append((delay,t))
            delay=0
        den=[t*x for x in rho[1:]]
        den[0]+=1
        rho=quotient([Fraction(0)]+rho[2:],den)
    assert not delay and rho==[0]
    return tuple(ans)

def table():
    for d in (1,3):
        for u,v in (((3,4),(4,3)) if d==1 else ((1,2),(2,1))):
            for eps,xi,zeta in product(signs,repeat=3):
                eta=eps if d==1 else -eps
                yield ((u,eps),(d,Fraction(xi,2)),(d,eta),(v,zeta))

def combined(n,a,b):
    """Prescribed lists at length 20 from concatenation and independently chosen scales."""
    A,B=a,b
    for x,y in product(A,B):
        for hx,hy in ((1,2),(10,1)):
            xs=tuple((d*hx,t) for d,t in x)
            ys=tuple((d*hy,t) for d,t in y)
            yield xs+ys
            yield ys+xs

def tests():
    A={((1,x),) for x in signs}
    B=set(table())
    assert len(A)==2 and len(B)==32
    mixed=set(combined(20,A,B))
    assert len(mixed)==256
    for n in (1,2,4,6,8,10,12,14,16,18,20):
        ds=set()
        others=Counter()
        for w in exhaustive(n):
            params=nonzero(w)
            poles=[t.denominator for d,t in params if t.denominator & (t.denominator-1)]
            if poles:
                others[poles[0]]+=1
            else:
                assert params not in ds
                ds.add(params)
        print(n, 'dyadic',len(ds),'other by first nondyadic denominator',dict(others), flush=True)
        if n in (2,10,20): assert ds=={2:A,10:B,20:mixed}[n]
        assert (len(ds),sum(others.values()))=={1:(1,0),2:(2,0),4:(8,0),8:(48,0),10:(32,0),16:(384,0),20:(256,16)}.get(n,(0,0))

if __name__=="__main__": tests()
