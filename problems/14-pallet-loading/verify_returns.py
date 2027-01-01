"""Independent replay in physical coordinates. Run python3 -B verify_returns.py."""
from collections import Counter
from itertools import permutations,product
from math import gcd
from return_sweeps import solve,levels
assert __debug__
stats=Counter()

def data(a,b,S,f,E,k):
    U=pow(b,-1,a)
    nu=1 if U*2<a else -1
    h=min(U,a-U)
    w=(b*h-nu)//a
    W=a*f*((S+2*f)*w-E*b)+2*nu
    H=b*((S+2*f)*h+k*a)-2*nu*f
    return (W,H,a,b),(nu,nu*f),w,h

def table(S,u):
    return ((u,S-u),(S-u,u))

def paint(d,signs,L):
    W,H,a,b=d
    sigma,tau=signs
    N,A=divmod(W*H,a*b)
    assert L.count==N and (L.u is None or L.u+L.v==A//2)
    for rk in (N,-1,1.0,True):
        try:L.tile(rk)
        except IndexError:pass
        else:raise AssertionError(rk)
    rows=[(1<<W)-1]*H
    C=0
    for rk in range(N):
        x,y,w,h=L.tile(rk)
        assert {w,h}=={a,b} and 0<=x<=W-w and 0<=y<=H-h,(d,signs,L,rk,x,y,w,h)
        C+=w==b
        mask=((1<<w)-1)<<x
        for j in range(y,y+h):
            assert rows[j]&mask==mask,(d,signs,L,rk,x,y,w,h)
            rows[j]^=mask
    assert C==L.horizontal
    holes=[]
    for y,bits in enumerate(rows):
        while bits:
            mask=bits&-bits
            holes.append((mask.bit_length()-1,y))
            bits^=mask
    for m,high in ((a,sigma==1),(b,tau==-1)):
        allowed=lambda Z:range(Z%m) if high else range(Z%m,m)
        assert Counter((x%m,y%m) for x,y in holes)==Counter(product(allowed(W),allowed(H)))
    observed=Counter(((x+1-sigma)%a,(-tau-y)%b) for x,y in holes)
    if L.u is not None:assert [observed[p] for p in product(range(2),repeat=2)]==[L.u,L.v,L.v,L.u]
    stats[L.kind]+=1
    stats['tiles']+=N
    stats['holes']+=len(holes)

def checks():
    for w in range(1,18):
        for E,c,f,L in product(range(1,20),range(1,15),(-1,1),range(-1,w+1)):
            b=2*w+c
            spans=[(-j*b)%w for j in range(1,E+1)] if f>0 else [(j*b)%w for j in range(E)]
            assert levels(E,b,w,f,L)==(max(spans)<=L)
            stats['residue maxima']+=1
    chosen=Counter()
    for a,b in product(range(3,25),repeat=2):
        if gcd(a,b)!=1:continue
        for S in range(1,min(a,b)-1):
            for E in (1,2,3,4):
                for k in ([-1,0,E,E+1] if E==1 else [E,E+1]):
                    for f in ([1] if k<E else [-1,1]):
                        d,signs,w,h=data(a,b,S,f,E,k)
                        W,H=d[:2]
                        if min(W,H)<=0 or W*H<a*b:continue
                        if k>=E:
                            span=(((S+2*f)*w-E*b)*f-b-2*w)
                            residues=[(-j*b)%w for j in range(1,E+1)] if f>0 else [(j*b)%w for j in range(E)]
                            valid=max(residues)<=span
                            key=(signs[0],f,E,k-E)
                        else:
                            # Minimize both orders directly over every split.
                            I,J=(b-1)//w-1,(a-1)//h-1
                            B=k+1
                            def valid_order(n,c):
                                return n>=c+J and min(n-c,n-J)>=2
                            valid=any(valid_order(n,I+2*B) and
                                      (valid_order(S-n,I) if not B else S+2-n>=I+2)
                                      for n in range(1,S+3))
                            key=('single',signs[0],B,I==1,J==1,w==1,h==1,I==J)
                        target=2*((S+2*f)*w*h-E*a*w+k*b*h)+E*a*b
                        verdict,L=solve(*d,signs=signs,horizontal=target)
                        assert verdict is valid,(d,signs,E,k,w,h,valid,verdict)
                        stats['floor decisions']+=1
                        if not valid:continue
                        assert L.horizontal==target
                        if chosen[key]>=2 or W*H//(a*b)>5500:continue
                        chosen[key]+=1
                        for u in sorted({0,L.u,S//2,S}):
                            ok,lay=solve(*d,mixed=table(S,u),signs=signs)
                            if not ok:
                                assert k<E and ok is None
                                continue
                            assert lay.u==u and lay.horizontal==target
                            paint(d,signs,lay)
                            dims=H,W,b,a
                            pair=-signs[1],-signs[0]
                            got,trans=solve(*dims,mixed=table(S,u),signs=pair)
                            assert got and trans.horizontal==target
                            paint(dims,pair,trans)
    print('distinct positive parameter groups',len(chosen))
    for a,b,S,k in [(29,23,16,-1),(13,10,8,-1),(11,8,6,-1),(15,11,8,0)]:
        d,signs,w,h=data(a,b,S,1,1,k)
        ok,L=solve(*d,signs=signs)
        assert ok
        paint(d,signs,L)
        print('one return',d,signs,L.count,L.horizontal,(L.u,L.v))


def broader():
    for d,z in [(2,2),(3,1),(3,2),(4,1),(5,1),(2,3)]:
        for nu in (1,-1):
            cases=[(1,1,1),(1,1,2),(-1,2,2),(-1,3,4)]
            if z==1:cases+=[(1,1,-1),(1,1,0)]
            for f,E,k in cases:
                t=d*z+3
                w=z*(E+1)+3
                h=w+1
                a,b=h*t+nu,w*t+nu
                S=(E+1)*t+(1 if nu==1 else 0) if f==1 else (E-1)*t-2
                if k>=E and nu==1 and f==1:S+=1
                if k<E:
                    I=t-d+(nu==1)
                    S=2*max(2*I,I+d) if k==-1 else 2*I+d+max(I,d)
                m=S+d*f
                W=a*f*(m*w-E*b)+d*nu
                H=b*(z*m*h+k*a)-d*z*nu*f
                dim=W,H,a,b
                signs=nu,nu*f
                ok,L=solve(*dim,signs=signs,span=d,repeat=z)
                assert ok,(dim,d,z,E,k,S)
                assert L.horizontal==d*(z*m*w*h-E*z*a*w+k*b*h)+E*a*b
                if W*H//(a*b)<8500 or d==3 and z==2 and f==-1 and E==2:
                    paint(dim,signs,L)
                    stats['larger-span physical boards']+=1
                else:
                    for idx in [0,L.count//2,L.count-1]:
                        x,y,c,r=L.tile(idx)
                        assert 0<=x<=W-c and 0<=y<=H-r
    # Test the complement case with n < 2d and the smallest possible J.
    for d in (3,4,5):
        w,h=4,5
        a=h*(d+1)-1
        b=w*(d+1)-1
        S=2*d+2
        W=a*((S+d)*w-b)-d
        H=b*((S+d)*h-a)+d
        ok,L=solve(W,H,a,b,span=d)
        assert ok
        paint((W,H,a,b),(-1,-1),L)
        stats['complement boards']+=1


def large():
    for bits in (16,137,521):
        E=1<<bits
        w=E+2
        h=w+1
        t=E+4
        for f,nu in [(1,-1),(-1,1)]:
            b=w*t+nu
            a=h*t+nu
            S=(E+f)*t
            d,signs,_,_=data(a,b,S,f,E,E+3)
            W,H=d[:2]
            ok,L=solve(*d,signs=signs,mixed=table(S,S//3))
            assert ok and L.horizontal==2*((S+2*f)*w*h-E*a*w+(E+3)*b*h)+E*a*b
            # Every nonempty array has the same order here.
            X=(W-2*nu)//a
            n=t+2
            band=(a-2*h)*X+4*nu
            for j in (1,2,E//2,E-1,E):
                count=j-int(f==-1)
                y=count*n*h+(j-1)*(a-2*h)
                start=count*n*h*X+(j-1)*band
                cut=j if f==1 else E-j
                x0=a*cut
                y0=b*y+nu*(-1-f)
                assert L.tile(start)==(x0,y0,b,a)
                assert L.tile(start+(a+2*h)*(b-2*w)-1)==(
                    x0+b*(a+2*h-1),y0+a*(b-2*w-1),b,a)
                for rk in (start,max(0,start-1),start+1,start+band-1,start+band,L.count-1):
                    x,y,c,r=L.tile(rk)
                    assert {c,r}=={a,b} and 0<=x<=W-c and 0<=y<=H-r
                    stats['large sampled ranks']+=1
            stats['exact band boundaries']+=10
            stats['max count bits']=max(stats['max count bits'],L.count.bit_length())
        S=(E+1)*t+1
        dim,signs,_,_=data(h*t+1,w*t+1,S,1,E,E)
        assert solve(*dim,signs=signs)==(False,None)
        d,z=E,E+1
        a=d*z+z+d+5
        b=a+1
        S=1
        W=a*(2*b+d-S)+d
        H=b*(2*a+z*(S-d))+d*z
        ok,L=solve(W,H,a,b,span=d,repeat=z)
        assert ok
        for rk in [0,L.count//2,L.count-1]:
            x,y,c,r=L.tile(rk)
            assert {c,r}=={a,b} and 0<=x<=W-c and 0<=y<=H-r
            stats['large sampled ranks']+=1
    for bad in [(1.,1.),(True,1),(1,True)]:
        try:solve(718,2529,24,19,signs=bad)
        except ValueError:continue
        raise AssertionError('noninteger signs accepted')


def packets():
    # Every 2-regular square is the union of two disjoint permutations.
    for n in range(2,6):
        seen=set()
        for p,q in product(permutations(range(n)),repeat=2):
            if p>=q or any(x==y for x,y in zip(p,q)):continue
            A=tuple(tuple(sorted(e)) for e in zip(p,q))
            if A in seen:continue
            seen.add(A)
            B=[tuple(i for i,r in enumerate(A) if j in r) for j in range(n)]
            def rank(row,x):return sum(u<x for u in row)
            if any((rank(A[i],j)-rank(A[i-1],j))*(rank(B[j],i)-rank(B[j-1],i))<0
                   for i,j in product(range(1,n),repeat=2)):continue
            stats['all small valid arrays']+=1
            pairs={(i,j):(rank(A[i],j),rank(B[j],i)) for i in range(n) for j in A[i]}
            counts=Counter(pairs.values())
            a0=min(counts[0,0],counts[0,1])
            assert a0>=1 and counts[0,0]==counts[1,1] and counts[1,0]==counts[0,1]
            for (i,j),sig in pairs.items():
                for t in range(1,1+n-max(i,j)):
                    if any(pairs.get((i+k,j+k))!=sig for k in range(t)):break
                    if any(sum(j<=p<j+t for p in A[r])!=1 for r in range(i,i+t)):continue
                    assert t<=2*a0
                    stats['candidate packets']+=1
    for n in (7,11,101):
        A=[(j,(j+1)%n) for j in range(n)]
        # The two-row pattern from the article has only one source and sink.
        ranks=Counter((rank(row,j),sum(j in A[r] for r in range(i)))
                      for i,row in enumerate(A) for j in row)
        assert ranks[(0,0)]==ranks[(1,1)]==1

def main():
    packets()
    print('packet checks',dict(stats))
    large()
    print('large binary inputs',dict(stats))
    broader()
    checks()
    d=(718,2529,24,19)
    for u in range(16):
        ok,L=solve(*d,mixed=table(15,u))
        assert ok and L.count==3982 and L.horizontal==1588
        paint(d,(-1,-1),L)
    print('PASS',dict(stats))

if __name__=='__main__':main()
