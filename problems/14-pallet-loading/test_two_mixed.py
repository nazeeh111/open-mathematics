"""Stand-alone regression for two_mixed.py. No other problem files needed.
Tiny boards are solved from scratch on physical cells via a first-free-cell
recurrence. The table and orientation are kept, without using the proofs.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd
from two_mixed import solve
if not __debug__:raise RuntimeError('Turn on assertions')
C=Counter()

def direct(W,H,a,b,signs):
    N,area=divmod(W*H,a*b)
    sig,tau=signs
    choices=[]
    for y in range(H):
        for x in range(W):
            q=[]
            for w,h in ((a,b),(b,a)):
                if x+w<=W and y+h<=H:
                    bits=sum(((1<<w)-1)<<(W*j+x) for j in range(y,y+h))
                    q.append((bits,(int(w==b),0,0,0,0)))
            i=(x+1-sig)%a;j=(-y-tau)%b
            if max(i,j)<2:
                z=[0]*5;z[1+2*i+j]=1
                q.append((1<<(y*W+x),tuple(z)))
            choices.append(q)
    @lru_cache(None)
    def visit(mask,hole):
        if mask==0:
            return {(0,0,0,0,0)} if hole==0 else set()
        acc=set()
        for bit,V in choices[(mask&-mask).bit_length()-1]:
            if bit&mask!=bit:continue
            z=hole-(bit.bit_count()==1)
            if z<0:continue
            for T in visit(mask^bit,z):
                acc.add(tuple(x+y for x,y in zip(V,T)))
        return acc
    found=visit((1<<(W*H))-1,area)
    C['states']+=visit.cache_info().misses
    return found

def paint(A):
    W,H,a,b=A.W,A.H,A.a,A.b
    cells=[(1<<W)-1 for _ in range(H)]
    hcount=0
    for rank in range(A.count):
        x,y,w,h=A.tile(rank)
        assert (w,h) in {(a,b),(b,a)} and 0<=x<=W-w and 0<=y<=H-h
        hcount+=(w==b)
        mask=((1<<w)-1)<<x
        for row in range(y,y+h):
            assert cells[row]&mask==mask
            cells[row]^=mask
    T=[0]*4
    for y,line in enumerate(cells):
        while line:
            bt=line&-line
            i=(bt.bit_length()-A.sign)%a;j=(-y-A.sign)%b
            assert max(i,j)<2
            T[2*i+j]+=1
            line^=bt
    assert hcount==A.horizontal and T==[A.u,A.v,A.v,A.u]
    C['painted boards']+=1;C['painted tiles']+=A.count

def expect_rejection(*args,**kw):
    try:solve(*args,**kw)
    except ValueError:return
    raise AssertionError(('should have rejected invalid or missing signs',args,kw))

def modulo_four():
    # The negative branch at modulus four has the same first residue
    # as the positive one. Compare physical covers, including both
    # arrangements of the two empty cells and both input axis orders.
    for W,H,a,b,N,hr in ((22,23,4,7,18,12),(13,14,5,4,9,6)):
        for A,B,x,y,s in ((W,H,a,b,-1),(H,W,b,a,1)):
            key=A,B,x,y
            obs=direct(*key,(s,s))
            assert obs=={(hr,0,1,1,0),(hr,1,0,0,1)}
            ans,plan=solve(*key)
            assert ans and plan.count==N and plan.horizontal==hr and plan.sign==s
            assert (ans,plan)==solve(*key,signs=(s,s))
            paint(plan)
            for u in (0,1):
                T=[[u,1-u],[1-u,u]]
                for n in range(N+1):
                    ok,L=solve(*key,T,n)
                    assert ok==(n==hr)
                    if ok:paint(L)
                    C['collision queries']+=1
            for p,q in product((-1,1),repeat=2):
                if (p,q)!=(s,s):expect_rejection(*key,signs=(p,q))
            # Changing only one order destroys this two-class promise.
            expect_rejection(B,A,x,y)
            expect_rejection(A,B,y,x)
            C['collision boards']+=1
    # Here both residues are 2 modulo four. Both branches are genuine,
    # and the user must still select one. In one of them no layout exists.
    for a,b,s in ((4,5,1),(5,4,-1)):
        key=18,18,a,b
        expect_rejection(*key)
        for v in (-1,1):
            signs=(v,1) if a==4 else (-1,v)
            ok,L=solve(*key,signs=signs)
            assert ok==(v==s)
            obs=direct(*key,signs)
            assert bool(obs)==ok
            if ok:
                assert obs=={(8,u,2-u,2-u,u) for u in range(3)}
                paint(L)
            C['ambiguous tie branches']+=1

def corner_pair(W,H,a,b,S):
    # This oracle uses products of the high and low multiplicities,
    # independently of the reader's four congruence tests.
    def eligible(m,width,height,sign):
        x,y=W%m,H%m
        hi=x*y
        lo=(m-x)*(m-y)
        if min(hi,lo)!=2*S:return []
        options=[]
        if hi<=lo and (x,y)==(width,height):options.append(sign)
        if lo<=hi and (m-x,m-y)==(width,height):options.append(-sign)
        return options
    return set(product(eligible(a,2,S,1),eligible(b,S,2,-1)))

def all_orders():
    # Both input orders of each pair occur, even if only one order
    # satisfies the promised products.
    signs=set(product((-1,1),repeat=2))
    outcomes=Counter()
    for a,b in product(range(3,16),repeat=2):
        if gcd(a,b)!=1:continue
        for W,H in product(range(3,61),repeat=2):
            n,z=divmod(W*H,a*b)
            if n==0 or z%2 or z==0 or z//2+2>min(a,b):continue
            S=z//2
            key=W,H,a,b
            choices=corner_pair(*key,S)
            tie=S+2==min(a,b)
            if not choices:
                expect_rejection(*key)
                C['outside products']+=1
                continue
            if tie:
                expect_rejection(*key)
                C['explicit ties']+=1
            else:
                assert len(choices)==1
                C['strict automatic']+=1
            for pair in signs-choices:expect_rejection(*key,signs=pair)
            for pair in choices:
                result=solve(*key,signs=pair)
                if not tie:
                    assert result==solve(*key)
                    outcomes[pair]+=1
                    if 4 in (a,b):C['strict modulus four']+=1
                if result[0]:
                    L=result[1]
                    assert L.count==n and L.sign==pair[0]==pair[1]
                    for k in (0,n-1):
                        x,y,u,v=L.tile(k)
                        assert 0<=x<=W-u and 0<=y<=H-v and {u,v}=={a,b}
                    C['admissible layouts']+=1
    assert set(outcomes)==signs
    print('strict by signs',sorted(outcomes.items()))

def exact_sign_types():
    class IntSubclass(int):
        pass
    for exponent in (45,2048):
        periods=2**exponent+1
        W=56+90*periods
        args=W,58,9,10
        ok,L=solve(*args,signs=(1,1))
        assert ok and (ok,L)==solve(*args)
        assert L.count==36+58*periods and L.horizontal==12+18*periods
        assert L.tile(L.count-1)==(W-9,48,9,10)
        # On the 45-bit shift, a float used to put the last tile above
        # the top wall. At 2048 bits, arithmetic with a float could fail
        # before a delayed type check. Both must be rejected on entry.
        for bad in (1.0,True,IntSubclass(1)):
            for pair in ((bad,1),(1,bad),(bad,bad)):
                expect_rejection(*args,signs=pair)
                C['inexact sign rejections']+=1
    for bad in (-1.0,False,IntSubclass(-1)):
        for pair in ((bad,-1),(-1,bad),(bad,bad)):
            expect_rejection(22,23,4,7,signs=pair)
            C['inexact sign rejections']+=1

def run():
    exact_sign_types()
    modulo_four()
    all_orders()
    for a,b in product(range(3,10),repeat=2):
        if gcd(a,b)!=1:continue
        for S,s,t in product(range(1,min(a,b)-1),(-1,1),(-1,1)):
            widths=[W for W in range(3,19) if (W-2*s)%a==(W+t*S)%b==0]
            heights=[H for H in range(3,19) if (H-s*S)%a==(H+2*t)%b==0]
            for W,H in product(widths,heights):
                N=W*H//(a*b)
                if not N:continue
                reps=lambda Z:sum((Z-a*i)%b==0 for i in range(Z//a+1))
                uniq=min(reps(W),reps(H))<=1
                observed=direct(W,H,a,b,(s,t))
                C['tiny boards']+=1;C['tied']+=S+2==min(a,b)
                C['several sums']+=not uniq
                for u in range(S+1):
                    v=S-u;T=[[u,v],[v,u]]
                    realizable={r for r,x,y,z,w in observed if x==u and y==z==v and w==u}
                    verdict,A=solve(W,H,a,b,T,signs=(s,t))
                    if S+2<min(a,b):
                        assert solve(W,H,a,b,T)==(verdict,A)
                    else:expect_rejection(W,H,a,b,T)
                    if uniq:assert verdict==bool(realizable),(W,H,a,b,(s,t),T,realizable)
                    if verdict is not None:assert verdict==bool(realizable)
                    if verdict:
                        assert A.horizontal in realizable
                        paint(A)
                    for hr in range(N+1):
                        f,_=solve(W,H,a,b,T,hr,(s,t))
                        if S+2<min(a,b):
                            assert solve(W,H,a,b,T,hr)[0]==f
                        if uniq or f is not None:assert f==(hr in realizable)
                        C['queries']+=1
    for a,b,W,H,S in [(7,9,166,164,4),(9,10,56,58,4),(7,9,23,25,4)]:
        out=[]
        for u in range(S+1):
            v=S-u
            ok,L=solve(W,H,a,b,[[u,v],[v,u]])
            if ok:paint(L);out.append((u,L.count,L.horizontal))
        assert out==([(u,432,144) for u in range(5)] if W==166
                    else [(u,36,12) for u in range(5)] if W==56 else [(2,9,3)])
        print('examples',W,H,out)
    for j in (16,256,2048):
        S=2**j;a=S+7;b=a+1
        for q in (0,S):
            W=a*(S+2)+2;H=b*(S+2)-2+q*a*b
            ok,A=solve(W,H,a,b,[[S//2]*2]*2)
            assert ok and A.horizontal==2*(S+2+q*b)
            for r in [0,1,S,S+2,(S+2)**2-1,A.count-1]:
                x,y,w,h=A.tile(r)
                assert 0<=x<=W-w and 0<=y<=H-h and {w,h}=={a,b}
                C['large ranks']+=1
    print('PASS',dict(C))
if __name__=='__main__':run()
