"""Independent finite checks of the two-class criterion at one unique wall."""
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from two_mixed import solve
from several_residues import Box,Certificate,Problem,forced_matrix,edges
if not __debug__:raise RuntimeError('enable assertions')
stats=Counter()
rng=Random(351)

def count(W,a,b):return sum((W-u*a)%b==0 for u in range(1+W//a))
def least(a,b,x,y):
    r=next(w for w in range(a*b) if (w-x)%a==(w-y)%b==0)
    return r if count(r,a,b) else r+a*b

def necessary(B,T,p,q):
    # In each unique direction all non-path edges must have zero mass.
    try:M,hr,cap=forced_matrix(B,T)
    except ValueError:return False
    if cap<0:return False
    for s,k,l,E in ((p,B.left,B.right,edges(2,B.a,B.U)),
                    (q,B.bottom,B.top,edges(2,B.b,B.Z))):
        if not s:
            path=[]
            while k!=l:
                e=next(z for z in E if z[0]==k)
                path.append(e)
                k=e[1]
            if any(sum(row) for e,row in zip(E,M) if e not in path):return False
        M=list(zip(*M))
    return True

def literal(L):
    W,H,a,b=L.W,L.H,L.a,L.b
    mask=[(1<<W)-1 for _ in range(H)]
    hor=0
    for z in range(L.count):
        x,y,u,v=L.tile(z)
        assert (u,v) in ((a,b),(b,a)) and 0<=x<=W-u and 0<=y<=H-v
        hor+=u==b
        row=((1<<u)-1)<<x
        for j in range(y,y+v):
            assert row&mask[j]==row
            mask[j]^=row
    assert hor==L.horizontal
    joint=[[0,0],[0,0]]
    for y,bits in enumerate(mask):
        while bits:
            col=bits&-bits
            i=(col.bit_length()-1+1-L.sign)%a
            j=(-y-L.sign)%b
            joint[i][j]+=1
            bits^=col
    assert joint==[[L.u,L.v],[L.v,L.u]]
    stats['physical boards']+=1;stats['tiles']+=L.count;stats['holes']+=2*(L.u+L.v)

def boards():
    for a,b in product(range(3,12),repeat=2):
        if gcd(a,b)!=1:continue
        for sigma,tau,S in product((1,-1),(1,-1),range(1,min(a,b)-1)):
            W0=least(a,b,2*sigma,-tau*S)
            H0=least(a,b,sigma*S,-2*tau)
            for p,q in [(0,0),(1,0),(0,1)]:
                W,H=W0+p*a*b,H0+q*a*b
                assert count(W,a,b)==p+1 and count(H,a,b)==q+1
                B=Problem(W,H,a,b,2,2,1-sigma,1+sigma,1-tau,1+tau,W*H//(a*b))
                for u in range(S+1):
                    v=S-u
                    T=[[u,v],[v,u]]
                    ans,L=solve(W,H,a,b,T,signs=(sigma,tau))
                    assert type(ans)==bool and ans==necessary(B,T,p,q),(B,T,ans)
                    stats['matrix equivalences']+=1
                    stats['at tie']+=S+2==min(a,b)
                    if ans:
                        stats['positive']+=1
                        stats['direct']+=L.d==2
                        stats['two bands']+=len(L._bands())==2
                        _,base,last=forced_matrix(B,T)
                        assert L.count==B.n and L.horizontal==base
                        assert solve(W,H,a,b,T,base,(sigma,tau))[0]
                        assert solve(W,H,a,b,T,base+a*b,(sigma,tau))[0] is False
                        if max(a,b)<=7 or rng.randrange(61)==0:literal(L)

def pad():
    for sign in (1,-1):
        a=9
        b=a+sign
        for u in range(4):
            v=3-u
            T=[[u,v],[v,u]]
            for g,k in [(1,1),(1,2),(3,2)]:
                W=a*5+2*sign+g*a*b;H=b*5-2*sign+k*a*b
                B=Problem.tight(W,H,a,b)
                M,base,cap=forced_matrix(B,T)
                for l in range(g*k+1):
                    ok,L=solve(W,H,a,b,T,base+l*a*b)
                    assert ok and L.full==l and cap>=l
                    literal(L);stats['orientation choices']+=1
    for u in range(5):
        ok,L=solve(166,164,7,9,[[u,4-u],[4-u,u]],144)
        assert ok
        literal(L);stats['opening tables']+=1

def huge():
    for j in (32,120,521,2048):
        t=2**j+8
        for d in (2,3,2**(j-2)+3):
            a=d*(t+3)+1
            b=a+d
            W,H=a*(t+1)+d,b*(t+1)-d
            B=Problem.tight(W,H,a,b)
            C=Certificate(B,[Box(0,0,0,d,0,d,t+1)],horizontal=t+1)
            assert len(C.parts)==1 and B.G==B.J==d
            for x,y in product((0,d//2,d-1),repeat=2):
                assert C.residue_count(x,y)==t
            for r in (0,t,t+1,t+2,B.n//2,B.n-1):
                x,y,w,h=C.tile(r)
                if r<=t:assert (x,y,w,h)==(a*r,b*r,b,a)
                else:
                    z=r-t-1
                    i=z//t
                    q=z-i*t
                    c=q+int(q>=i)
                    assert (x,y,w,h)==(a*c+d*(c>i),b*i-d*(i>c),a,b)
                stats['large supplied ranks']+=1
            stats['large single records']+=1
        for sign in (-1,1):
            a=t+7;b=a+sign;S=t
            for q in (0,t):
                W=a*(S+2)+2*sign
                H=b*(S+2)-2*sign+q*a*b
                u,v=S//2,S-S//2
                T=[[u,v],[v,u]]
                B=Problem.tight(W,H,a,b)
                ans,L=solve(W,H,a,b,T)
                assert ans and L.count==B.n
                M,base,last=forced_matrix(B,T)
                assert L.horizontal==base
                # Distinct marks must be independent on both 3-cycles.
                # Thus at most one type can be selected.
                assert sum(map(sum,M))-max(map(max,M))>=S+2
                for i in [0,L.count-1,S+1,S+2,(S+2)**2-1,
                          *[rng.randrange(L.count) for _ in range(24)]]:
                    x,y,w,h=L.tile(i)
                    assert (w,h) in [(a,b),(b,a)] and 0<=x<=W-w and 0<=y<=H-h
                    stats['large two-class ranks']+=1
                stats['large two-class boards']+=1
                stats['max count bits']=max(stats['max count bits'],L.count.bit_length())
if __name__=='__main__':
    huge();print('large',dict(stats),flush=True)
    pad();print('padding',dict(stats),flush=True)
    boards();print('PASS',dict(stats),flush=True)
