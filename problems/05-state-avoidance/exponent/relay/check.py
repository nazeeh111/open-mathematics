#!/usr/bin/env python3
"""The fixed-suffix obstruction. Use actual raw rows and independent block actions."""
from array import array
from math import isqrt
import json


class Copy:
    def __init__(self,p,off):
        self.p=p
        self.off=off
        self.m=4*p*p
        self.B=4*self.m-4*p
        self.D=2*self.B+p
        self.N=2*self.D+1
        self.A=self.B+p-self.m
        self.O=off+1+self.D
        self.G=off+1
        self.charge=2*self.m-4*p
        self.last=3*self.m-p

    def append(self,a,b,patch,to):
        assert len(a)==len(b)==self.off
        # The two different active endpoints are the only cross-edges.
        a.append(self.G)
        b.append(self.off)
        for i in range(self.D):
            a.append(to if i==patch else self.O if self.A<=i<=self.B else self.off)
            b.append(self.G+(i+1)%self.D)
        start=self.B-self.m
        marker=0
        for i in range(self.D):
            b.append(self.O+(i+1)%self.D)
            if self.B<=i<self.B+self.p:
                a.append(self.off)
                continue
            a.append(self.O+marker%self.m)
            j=i if i<self.B else i-self.p
            marker+=1+int(start<=j<start+2*self.m and (j-start+1)%self.p==0)
        assert marker==8*self.m
        assert len(a)==len(b)==self.off+self.N

    def move(self,x,u):
        if x==self.off:return x
        base=self.G if x<self.O else self.O
        return base+(x-base+u)%self.D

    def in_image(self,x):
        return x==self.off or x==self.G or self.O<=x<self.O+self.m


def check(k):
    a,b=array('I'),array('I')
    U=Copy(k,0)
    V=Copy(11*k-1,U.N)
    U.append(a,b,U.B,V.off)
    V.append(a,b,V.A,U.off)
    n=len(a)
    assert n==64*(k*k+V.p*V.p)-14*(k+V.p)+2 and len(b)==n
    assert V.A%U.D==12*k*k+18*k+15
    shift=U.B-V.A%U.D
    assert 0<shift and shift+k<U.m
    assert (2*V.m)%U.D==8*k*k+34*k+8!=U.B
    assert V.last%U.D==12*k*k+40*k+13!=U.B
    assert V.p>10*k
    # Check every clock edge and the strong connectivity certificate.
    # Each q can reach its two rings, the other q and all its own states.
    # From either ring rotate to a state whose gate returns to q.
    for C,J,patch in [(U,V,U.B),(V,U,V.A)]:
        assert a[C.off]==C.G and a[C.G+patch]==J.off
        assert C.A<C.B-1 and a[C.G+C.B-1]==C.O
        assert a[C.G]==C.off==a[C.O+C.B]
        assert b[C.off]==C.off
        for origin in [C.G,C.O]:
            x=origin
            for j in range(C.D):
                assert x==origin+j and b[x]==C.move(x,1)
                x=b[x]
            assert x==origin
    R=set(a)
    assert len(R)==U.m+V.m+4
    assert all(U.in_image(x) or V.in_image(x) for x in R)
    def H(x,u):
        return a[(U if x<V.off else V).move(x,u)]
    def apply(S,u):
        return {H(x,u) for x in S}
    S=[x for x in range(n) if H(a[x],V.A)==0]
    T=[x for x in S if x in R]
    assert len(S)<=8*k+1
    assert T==list(range(U.O+shift,U.O+shift+k))+[V.off]
    # Count all possible memberships in the smaller ring for each
    # rotation after a gate, by sliding one anchor-length window.
    flags=[int(x in S) for x in range(U.O,U.O+U.D)]
    assert all(x==V.off or U.O<=x<U.O+U.D for x in S)
    total=sum(flags[:U.m])
    peak=total
    for i in range(U.D):
        total+=flags[(i+U.m)%U.D]-flags[i]
        peak=max(peak,total)
    assert peak<=2*k
    def cutoff(allowance):
        j=(isqrt(1+4*allowance)-1)//2
        assert j*(j+1)<=allowance<(j+1)*(j+2)
        return (j+1)*V.charge
    fixed=cutoff(7*k-1)
    changing=cutoff(k-1)
    assert fixed>n and 0<changing<=fixed
    # Mapped anchor intervals in each copy. Check all exceptional windows
    # at the two patched endpoints without evaluating the formula for lift.
    def endpoint(C,u):
        start=0 if u==C.A else C.p
        sample=[H(C.O+i,u) for i in range(start,start+C.m-C.p)]
        assert all(C.O<=y<C.O+C.m for y in sample)
        y=sample[0]-C.O
        prev=-2*C.p
        for i in range(1,len(sample)):
            d=(sample[i]-sample[i-1])%C.m
            assert 1<=d<=2
            if d==2:
                assert i-prev>=C.p
                prev=i
            y+=d
        assert y-(sample[0]-C.O)>=C.m+C.p-2
    endpoint(U,U.B)
    endpoint(V,V.A)
    # The original small-copy word is also an explicit avoiding word.
    def power(S,u,r,C):
        # Exponentiate only on this copy's projected alphabet when required.
        if not r:return S
        if r<4:
            for _ in range(r):S=apply(S,u)
            return S
        domain={C.off,C.G}|set(range(C.O,C.O+C.m))
        assert S<=domain
        f={x:H(x,u) for x in domain}
        assert set(f.values())<=domain
        while r:
            if r&1:S={f[x] for x in S}
            r>>=1
            if r:f={x:f[y] for x,y in f.items()}
        return S
    Y={U.off,U.G}|set(range(U.O,U.O+U.m))
    Y=apply(power(Y,2*U.m,k,U),U.last)
    assert 0 not in Y and max(2*U.m,U.last)<V.A
    # A single return block avoiding the mixed test.
    Y={V.off,V.G}|set(range(V.O,V.O+V.m))
    Y=apply(power(Y,2*V.m,V.p,V),V.last)
    assert V.off not in Y and all(x>=V.off for x in Y)
    # Bound the small-copy image by the whole post-gate image while
    # preserving this exact large-copy computation. Neither clock run
    # has residue B on the first ring.
    Y|={x for x in R if x<V.off}
    d=(shift-(U.m-3*k))%U.m
    tail=[2*U.m]*k+[d]+[0]*((k+1)%2)
    assert len(tail)%2==0 and max(tail)<V.charge
    for u in tail:Y=apply(Y,u)
    assert Y<=R and not Y.intersection(T)
    obstruction=(V.p-9*k)*V.charge
    direct=1+V.p*(2*V.m+1)+V.last+1+sum(i+1 for i in tail)
    assert direct>=obstruction
    # Apply an explicit reset to the full gate image. Each operation is
    # evaluated by the raw clock cycles and the actual gate row.
    reset=1
    todo={x for x in R if x<V.off}
    def compress(C,Z):
        nonlocal reset
        # One long power first. The remainder has few occupied positions.
        Z=power(Z,C.B+1,C.m,C)
        reset+=C.m*(C.B+2)
        t=0
        while any(x>=C.O for x in Z):
            x=max(Z)
            i=(C.O-x)%C.m
            old=len(Z-{C.off,C.G})
            Z=apply(apply(Z,i),C.B+1)
            assert len(Z-{C.off,C.G})<old
            reset+=i+1+C.B+2
            t+=1
        Z=apply(apply(Z,C.B-1),C.B+1)
        reset+=2*C.B+2
        assert Z=={C.off}
        return t
    t=compress(U,todo)
    assert U.B+1<V.A and H(H(U.off,0),U.B)==V.off
    reset+=U.B+2
    # Every other trajectory is now in the second gate image.
    j=compress(V,{x for x in R if x>=V.off})
    return dict(k=k,r=V.p,n=n,raw_mixed=len(S),projected_mixed=len(T),
                suffix=V.A+2,projected_barrier=(V.p-k)*V.charge,
                bounded_prefix_barrier=obstruction,mixed_return=direct,
                fixed_or_initial_gate_prefix_lt=fixed,
                arbitrary_moving_prefix_lt=changing,max_small_window_hits=peak,
                lower=k*U.charge,upper=2*k*U.m+3*U.m+2,reset=reset,
                extra_passes=[t,j])

if __name__=='__main__':
    assert __debug__
    print(json.dumps([check(k) for k in [12,13]],indent=2,sort_keys=True))
