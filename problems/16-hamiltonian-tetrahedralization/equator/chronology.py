"""Sharp chronology obstruction for a prescribed universal equator.

The positive sign is the sign of det(b-a,c-a,d-a), so a positive
quadruple abcd replaces the diagonal ac by bd.
"""
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q
from universal import hull,signotope
from layers import det,check_mesh,layer_order,middle_arcs


def signs(n):
    """Assign increasing quadruples in lexicographic order."""
    A=list(combinations(range(n),4))
    index={t:i for i,t in enumerate(A)}
    checks=[[] for _ in A]
    for five in combinations(range(n),5):
        packet=[index[t] for t in combinations(five,4)]
        # A prefix whose last sign differs from its first cannot change again.
        for i in range(2,5):
            checks[packet[i]].append((packet[0],packet[i-1]))
    s=[0]*len(A)

    def extend(j):
        if j==len(A):
            yield dict(zip(A,s))
            return
        choice=0
        for x,y in checks[j]:
            if s[x]!=s[y]:
                if choice and s[y]!=choice:
                    return
                choice=s[y]
        for v in ((choice,) if choice else (-1,1)):
            s[j]=v
            yield from extend(j+1)
    return extend(0)


H=(-17,9,3,-1,-18,-10,-16,-14)
psi={i:Q(H[i]+17+i,i*i) for i in range(1,8)}


def jump(a,b,psi):
    """Necessary condition after identifying the sites of one short arc."""
    if a[0] or b[0]:
        return False
    i,j=a[1:]
    k,l=b[1:]
    return ((j<=k and psi[i]<psi[j]<=psi[k]<psi[l]) or
            (l<=i and psi[j]<psi[i]<=psi[l]<psi[k]))


def search(n,S,relax=None):
    inputs,outputs,moves=set(),set(),{}
    for t,sign in S.items():
        a,b,c,d=combinations(t,3)
        L,R=(a,c),(b,d)
        if sign<0:
            L,R=R,L
        inputs.update(L)
        outputs.update(R)
        moves[L]=R
    X=frozenset(inputs-outputs)
    Y=frozenset(outputs-inputs)
    assert len(X)==len(Y)==n-2

    @lru_cache(None)
    def check(T,previous):
        if T==Y:
            return True
        for pair in combinations(sorted(T),2):
            if pair not in moves:
                continue
            if previous and not set(previous)&set(pair):
                if not relax or not any(jump(a,b,relax) for a in previous for b in pair):
                    continue
            after=moves[pair]
            if check((T-set(pair))|set(after),after):
                return True
        return False

    ans=check(X,())
    return ans,check.cache_info().currsize


def small():
    for n,target in enumerate((2,10,148,7686),4):
        count=0
        for S in signs(n):
            ok,_=search(n,S)
            assert ok
            count+=1
        assert count==target
        print('sites',n,'signotopes',count,'all have a traversal in flip order')


def points(q):
    # Cluster labels start at 0, followed by the seven unchanged sites.
    d=10**6*q
    P=[(100*i*d*d,100*i*i*d,-1700*d**3-100*i*d*d+19*i*i*d+100*i**3,100*d**3)
       for i in range(q)]
    P.extend((i,i*i,H[i],1) for i in range(1,8))
    return P


def exchanged(P,F,q,base):
    """A chronological traversal after exchanging a single consecutive pair."""
    from recover import recover
    if base==8:
        x=4
        cycle='1234657'
        group1='0246 0126'
        group2='0167 1267 2567 2456 2345 2357 1237'
        initial='012 024 046 067 234 567'
        failure='01265'
        signs='++++-+++-'
    else:
        assert base==12
        x=3
        cycle='123456798ab'
        group1='0236 2346 2456 0256 0125 0156'
        group2='016b 168b 1568 5678 5789 1589 189b 89ab 19ab 01ab'
        initial='012 023 036 06b 346 456 678 68b 789 8ab'
        failure='05698'
        signs='+---+++-+---+---'

    def sites(word,z=0):
        return tuple(z if i=='0' else int(i,16)+q-1 for i in word)
    C=tuple(range(q))+sites(cycle)
    assert not signotope(P,sites(failure))
    M=[(i,i+1,q-1+x,q+5) for i in range(q-1)]
    M.extend(sites(word,q-1) for word in group1.split())
    M.extend((i,i+1,q,q+5) for i in reversed(range(q-1)))
    M.extend(sites(word) for word in group2.split())
    check_mesh(P,M,set(F))
    orders=layer_order(P,M,C)
    assert orders['flips']==M
    assert recover(M,P,through=[(C[i-1],C[i]) for i in range(len(C))])
    if q==1:
        assert set(orders['bottom'])=={sites(w) for w in initial.split()}
        assert ''.join('+' if det(P,tuple(sorted(t,key=C.index)))<0
                       else '-' for t in M)==signs
    print('one exchange',base,'cluster size',q,'traversal in flip order',len(M))


def example(q):
    P=points(q)
    C=tuple(range(q+7))
    def t(j,x):
        return tuple([j]+[q-1+i for i in x])
    E={t(0,v) for v in ((1,7),(4,6),(6,7))}
    E.update(t(q-1,v) for v in ((1,2),(2,4)))
    E.update(tuple(q-1+int(i) for i in s) for s in
             ('123','137','234','345','357','456','567'))
    E.update((j,j+1,q-1+i) for j in range(q-1) for i in (1,4))
    F=hull(P)
    assert set(F)==E and signotope(P,C)
    exchanged(P,F,q,8)
    assert all(det(P,t) for t in combinations(C,4))
    apex=q+3
    order=[t(q-1,(1,2))]
    order.extend(tuple(q-1+int(i) for i in s) for s in ('123','137','357','567'))
    order.extend((t(0,(6,7)),t(0,(1,7))))
    order.extend((j,j+1,q) for j in range(q-1))
    M=[tuple(sorted((apex,)+f)) for f in order]
    check_mesh(P,M,E)
    assert len(set(M[0])&set(M[-1]))==3
    assert not middle_arcs(M,F,C)
    assert layer_order(P,M,C)
    S={t:(1 if det(P,t)<0 else -1) for t in combinations(C,4)}
    if q==1:
        assert min(psi,key=psi.get)==4 and max(psi,key=psi.get)==1
        assert psi[4]<Q(19,100)<min(psi[i] for i in psi if i!=4)
        assert len(set(psi.values()))==7
        ok,count=search(8,S,psi)
        assert not ok and count==115
        print('relaxed states',count,'success',ok)
    if q<=5:
        ok,count=search(len(P),S)
        assert not ok
        print('sites',len(P),'cycle cells',len(M),'ordinary states',count,'success',ok)
    else:
        print('sites',len(P),'cycle cells',len(M),'geometry and order verified')


def unique(q):
    """Twelve-site base with only one universal equator."""
    from chain import orders
    H=(-52,225,131,-9,12,126,-184,9,-122,213,175,-196)
    psi={i:Q(H[i]-H[0]-109*i,i*i) for i in range(1,12)}
    assert len(set(psi.values()))==11 and max(psi,key=psi.get)==1
    assert psi[3]<-27<min(psi[i] for i in psi if i!=3)
    d=10**6*q
    P=[(i*d*d,i*i*d,-52*d**3+109*i*d*d-27*i*i*d+i**3,d**3)
       for i in range(q)]
    P.extend((i,i*i,H[i],1) for i in range(1,12))
    C=tuple(range(q+11))
    F=hull(P)
    assert all(det(P,t) for t in combinations(C,4)) and signotope(P,C)

    def t(s):
        labels="0123456789ab"
        return tuple([0 if a=="x" else q-1+labels.index(a) for a in s])

    E={t(s) for s in ("012 023 x1a x36 x6b xab 125 159 19a 234 245 346 "
                      "456 567 579 678 68b 789 89a 8ab").split()}
    E.update((j,j+1,q-1+i) for j in range(q-1) for i in (1,3))
    assert set(F)==E
    exchanged(P,F,q,12)
    order=[t(s) for s in ("012 125 245 456 567 678 789 579 159 19a "
                          "89a 8ab 68b x6b xab x1a").split()]
    order.extend((j,j+1,q) for j in range(q-1))
    M=[tuple(sorted((q+2,)+f)) for f in order]
    check_mesh(P,M,E)
    assert len(set(M[0])&set(M[-1]))==3
    assert not middle_arcs(M,F,C) and layer_order(P,M,C)
    if q==1:
        S={t:(1 if det(P,t)<0 else -1) for t in combinations(C,4)}
        assert search(12,S)==(False,3254)
        assert search(12,S,psi)==(False,3785)
        candidates=list(orders(F))
        assert len(candidates)==674
        assert [u for u in candidates if signotope(P,u)]==[C]
        print('ordinary states 3254, relaxed states 3785, 674 equators, one universal')
    print('larger base, sites',len(P),'cycle cells',len(M))


if __name__=='__main__':
    for q in (1,2,3,4,5,10):
        example(q)
    for q in (1,2,3,6):
        unique(q)
    small()
