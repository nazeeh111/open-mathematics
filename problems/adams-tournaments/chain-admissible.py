"""Exact admissible test inputs, validating the two single-letter branches.
Chain vertices are odd integer coordinates measured in half-steps. Pivot
coordinates are even, with arbitrary ties. T is specified by its coordinates
and finite sets of reversed pairs, so construction scales to very large m.
"""
from fractions import Fraction as Q
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled")

def cyclic(q): return tuple(zip(q,q[1:]+q[:1]))

def test(name,m,P,t,chain_flips,back,q,w):
    # P contains physical coordinates (integral chain cut positions).
    X=tuple(P)
    assert 0<=t<=m and t not in P.values()
    assert all(0<=i<=m for i in P.values())
    xorder={x:i for i,x in enumerate(X)}
    # Coordinates doubled from this point on.
    c=lambda x:2*P[x] if x in P else x
    d=lambda x:abs(c(x)-2*t)
    B=lambda x:c(x)>2*t
    def edge(x,y):
        assert x!=y
        if x in P and y in P:
            result=(P[x],xorder[x])<(P[y],xorder[y])
            return result ^ ((x,y) in back or (y,x) in back)
        return (c(x)<c(y)) ^ ((x,y) in chain_flips or (y,x) in chain_flips)
    for x in X:
        changes=[v for y,v in chain_flips if y==x]
        assert all(0<v<2*m and v%2==1 for v in changes)
        assert sum((1 if v>c(x) else -1) for v in changes)==0
    rho={x:max([2]+[abs(c(x)-v) for y,v in chain_flips if y==x]) for x in X}
    E={x for x in X if d(x)<=2*rho[x]}
    R=len(E)
    grouped=Counter(d(x) for x in X)
    D=max(Q(2*sum(cnt for k,cnt in grouped.items() if k<=j),j) for j in grouped)
    U=max(Q(rho[x],d(x)) for x in X)
    assert D*(1+R+U)<=Q(1,4096)
    b,a=q[0],q[-1]
    assert edge(b,a) and B(b) and not B(a)
    assert len(set(q))==len(q) and all(edge(x,y) for x,y in zip(q,q[1:]))
    assert w in q and edge(a,w) and edge(w,b)
    ell=c(b)-c(a)
    p=sum(B(x) and not B(y) for x,y in cyclic(q))
    M=p+R+1
    if {b,a}&E:
        assert name=='exceptional'
        s=(1+U)*ell
    else:
        assert name=='ordinary' and ell<128*M and ell>=4*d(w) and ell<=8*d(w)
        assert any(B(x)==B(w) and d(x)>=ell/2 for x in [a,b])
        s=Q(ell,4)
    Xs={x for x in X if x in E or d(x)<=2*s}
    i=q.index(w)
    u,v=q[i-1],q[i+1]
    assert u in X and v in X and {u,v}.isdisjoint(Xs)
    assert not B(u) and B(v) and edge(v,u)
    out=q[:i]+q[i+1:]+(w,)
    assert [(x,y) for x,y in cyclic(out) if not edge(x,y)]==[(u,v)]
    assert sum(B(x) and not B(y) for x,y in cyclic(out))==p
    assert (c(v)-c(u))>ell
    j=out.index(v)
    path=out[j:]+out[:j]
    assert path[-1]==u and all(edge(x,y) for x,y in zip(path,path[1:]))
    # Recover the input from only the new path and old pattern.
    j=path.index(w)
    assert path[j-1]==a and path[(j+1)%len(path)]==b
    temp=path[:j]+path[j+1:]+(w,)
    i=temp.index(b)
    assert temp[i:]+temp[:i]==q
    # Verify strong connectivity by a directed base cycle, with an arc
    # into and out of every remaining pivot to that base.
    assert P[u]==0 and P[v]==m and not any(x in [u,v] for x,_ in chain_flips)
    for x in X:
        if x not in (u,v):
            assert any(edge(z,x) for z in (u,v,1,2*m-1))
            assert any(edge(x,z) for z in (u,v,1,2*m-1))
    print(name,"m",m,"k",len(X),"D",D,"U",U,"R",R,
          "D(1+R+U)",D*(1+R+U),"p",p,"length",Q(ell,2),"64M",64*M,
          "transferred length",Q(c(v)-c(u),2),"|X_s|",len(Xs),flush=True)

m=2**25
t=m//2
P={'a':t-2**14,'b':t+2**14}
w=2*t-8193
q=('b',)
back={('b','a'),('b','u1'),('v1','u1'),('v511','a')}
for i in range(1,512):
    u,v='u'+str(i),'v'+str(i)
    P[u]=0
    P[v]=m
    if i>1: back.add(('v'+str(i-1),u))
    q+=(u,w,v) if i==1 else (u,v)
q+=('a',)
P['v1']=P.pop('v1') # Other tied far-right pivots send an arc to v1.
test('ordinary',m,P,t,set(),back,q,w)

m=2**21
t=m//2
a,w=2*t-1,2*t+1
P={'u':0,'z':1,'b':t+2**16,'v':m}
q=('b','u',w,'v','z',a)
test('exceptional',m,P,t,{('b',a),('b',2*P['b']+1)},{('v','u'),('b','u'),('v','z')},q,w)


def equality():
    # Pivot gaps with cuts 0,m have protected first letters 1,...,510.
    # All steps between a higher-cut and lower-cut pivot go backwards.
    # There are p-1 old gaps and the new slot between the two near pivots.
    m = 2**25
    t = m//2
    slots = 510
    p = slots+1
    k = 2*p
    ell = 2**15
    D = max(Q(2, ell//2), Q(k, t))
    assert D*(1+Q(2, ell)) <= Q(1, 4096)
    assert ell == 64*(p+1)
    # Nearest two left-of-cut letters, specified by 1-based chain index.
    # They fit all old gaps after the protected letters, or can be unused.
    a, b = t-1, t
    assert slots < t-ell//8 < a < b <= t
    instances = set()
    for first in range(p):
        for second in range(p):
            recovered = [0, 0]
            for i in {first, second}-{0}:
                word = [i]+([a] if first == i else [])+([b] if second == i else [])
                assert sorted(word) == word and word[0] == i
                for x in word[1:]:
                    recovered[x-a] = i
            assert tuple(recovered) == (first, second)
            instances.add(tuple(recovered))
    bound = (1+p+2*D)*(1+p+6*D)
    assert len(instances) == p*p and Q(996,1000)*bound < p*p < bound
    print('equality case m', m, 'k', k, 'p', p, 'length', ell,
          'two-letter preimages', len(instances), 'inverse bound', bound)


equality()
eps=Q(1,4096)
density=Q(12,65536)+Q(768,65536**2)
S=Q(1020)/(1-848*eps)
Qb=(12+2*1300*eps)/(1-4*eps)
assert density<eps and S<1300 and Qb<14 and (1300+14)*eps<1
print("density",density,"S factor",S,"Qb/epsilon factor",Qb,"final factor",(1300+14)*eps)
