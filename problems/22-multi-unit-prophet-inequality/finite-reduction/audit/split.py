"""Exact checks of both sides of the beta identity and of the binary simulation."""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit("enable assertions")

def moment(k,b,x):
    return sum((-1)**j*comb(b,j)*x**(k+j+1)/(k+j+1) for j in range(b+1))

def beta(k,M,q):
    # First integrate the two branches in B, then integrate the resulting
    # powers against p^(k-1) (1-p)^(M-1) dp, keeping the normalization explicit.
    N=k+M
    m=M-1
    density=(N-1)*comb(N-2,k-1)
    mass=moment(k-1,m,q)
    low=moment(k,m,q)
    z=0 if q==0 else (1-q)*((1-q)/q)**m*moment(k+m,0,q)/M
    left=N*density*(low-z)
    right=N*q*(m*(1-density*mass)+Q(k,N)-density*low)/M
    direct=sum(min(k,j)*comb(N-1,j)*q**j*(1-q)**(N-1-j) for j in range(N))
    assert left+right==direct,(k,M,q,left+right,direct)

def target(p,M,q):
    if p>=q:
        return q*(p+(1-p)*Q(M-1,M))
    t=(1-q)*p/(q*(1-p))
    return p-(1-q)*p*t**(M-1)/M

def rule(y,j,b,M):
    if y==M:
        return Q(j,j+b),Q(1),False
    if y<Q(1,2):
        return Q(1,3),Q(0),True
    # Choose a rational posterior root first, then solve for the cutoff.
    lo,hi=Q(0),Q(1)
    for _ in range(100):
        r=(lo+hi)/2
        if M*r**(M-1)>=y:
            hi=r
        elif 1+(M-1)*r**M<=y:
            lo=r
        else:
            eta=(y-M*r**(M-1))/(1+(M-1)*r**M-M*r**(M-1))
            return 1-eta,r,False
    raise AssertionError('root')

def enumerate_tree(k,M):
    # Keep the two flag masses as separate states through every history.
    layer=[(k,M,Q(1),Q(0))]
    C=Z=forced=exhausted=Q(0)
    events=[]
    clips=0
    while layer:
        j,b,u,v=layer.pop()
        p=u+v
        if j==0:
            exhausted+=p
            continue
        if b==0:
            Z+=u*M
            C+=p*j/7
            forced+=p
            events.append((p*j,Q(6,7),[(p*j-u,Q(0))]))
            continue
        a,r,clip=rule(M*u/p,j,b,M)
        assert 0<a<1
        skip=u if clip else p*(1-a)/M
        if clip:
            clips+=1
        take=u-skip-p*(1-a)*Q(M-1,M)*r**M
        reject=u-skip-take
        take2=a*p-take
        reject2=v-take2
        assert min(skip,take,reject,take2,reject2)>=0
        assert take==p*a*r**(M-1) and reject+reject2+skip==p*(1-a)
        layer.append((j-1,b,take,take2))
        layer.append((j,b-1,reject,reject2+skip))
        events.append((p,a,[(take,reject),(take2,reject2)]))
    assert forced+exhausted==1
    for i in range(13):
        q=Q(i,12)
        real=sum(min(s,q*(s+r)) for _,_,rows in events for s,r in rows)
        ideal=sum(w*target(a,M,q) for w,a,_ in events)
        assert M*(real-ideal)>=q*(C-Z)
    return clips

for k in range(1,15):
    for M in range(2,15):
        for i in range(17):
            beta(k,M,Q(i,16))
assert sum(enumerate_tree(k,M) for k in range(1,7) for M in range(2,6))>0
print("3094 beta identities and 24 binary trees passed, including clips.")
