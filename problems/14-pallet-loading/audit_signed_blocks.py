"""Independent arithmetic, phase, and physical checks for signed_blocks.

Run from problems/14-pallet-loading with python3 -B audit_signed_blocks.py.
Only the small verification examples here are expanded. The reader is indexed.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from pathlib import Path
from random import Random

import signed_blocks as sb
from test_signed_blocks import family, interval

stats = Counter()
rng = Random(5519)


def geometry(data, expected, records, literal=False):
    A,B,a,b=data
    total=0
    boxes=[]
    tiles=[]
    for record in records:
        if record is None:
            continue
        x,y,u,v,c,r=record
        assert min(x,y)>=0 and min(c,r)>0 and sorted((u,v))==sorted((a,b))
        X,Y=x+u*c,y+v*r
        assert X<=A and Y<=B
        boxes.append((x,y,X,Y))
        total+=c*r
        if literal:
            tiles.extend((i,j,i+u,j+v) for i in range(x,X,u) for j in range(y,Y,v))
    assert total==expected
    for (x,y,X,Y),(s,t,S,T) in combinations(boxes,2):
        assert X<=s or S<=x or Y<=t or T<=y
    stats['box pairs']+=len(boxes)*(len(boxes)-1)//2
    stats['grids']+=len(boxes)
    if literal:
        assert len(tiles)==expected
        # Test all currently intersecting x-projections, including those in a grid.
        active=[]
        for x,y,X,Y in sorted(tiles):
            active=[row for row in active if row[0]>x]
            for _,t,T in active:
                assert t>=Y or T<=y
            active.append((X,y,Y))
        stats['literal placements']+=len(tiles)


def check(data, n, literal=False):
    p=sb.bounds(*data)
    assert p and p.upper==n and p.lower==n
    assert sb.decide(*data,n) is True and sb.decide(*data,n+1) is False
    assert sb.verify(*data,n,p) and not sb.verify(*data,n+1,p)
    word=sb.encode(*data)
    # Independently parse the 14 fixed fields and the final axis bit.
    width=max(data).bit_length()
    assert len(word)==14*width+1 and set(word)<={'0','1'}
    values=[int(word[i*width:(i+1)*width],2) for i in range(14)]
    assert values==[p.W,p.H,p.a,p.b,p.z,p.k,p.L,p.tau,p.beta,p.q,p.T,p.gamma,p.y,p.scale]
    assert int(word[-1])==p.flip and sb.verify_bits(*data,n,word)
    assert p.slots==3*p.q+3
    geometry(data,n,(p.grid_at(i) for i in range(p.slots)),literal)
    stats['exact boards']+=1


def generated(k,T,q,gamma,tau,y,beta):
    # A broader, independent family of basis vectors.
    L=max(k*T*tau,k*(tau+y))+rng.randrange(1,6)
    while gcd(L,tau)!=1:
        L+=1
    z=k*T+rng.randrange(1,4*k*(T+q+gamma+2))
    while gcd(k,z)!=1:
        z+=1
    if beta>=z or z<=2*k*q:
        return
    K0=(-pow(z,-1,k))%k
    K=(gamma+3)*k+K0
    a=z*L+k*tau
    b=(K*a+L)//k
    D=gamma*a+T*L-y
    m=z+k*q
    F=q*L-tau
    H=(m+beta)*b-F
    E=k*T*tau
    assert gcd(a,b)==1 and (z*b+tau)%a==0
    w=D*pow(b,-1,a)%a
    Q=q*w+rng.randrange(1,9)
    W=Q*b-D
    c=z-beta
    clean=a//k-(D%a)-E+tau
    ok=(b>D+F+E and a>=k*(D%a+E) and c>k*q*(k*gamma+3)
        and c*clean>k*q*gamma*(a-k*(D%a)))
    P=a//k-L
    separate=a>(k*T-2)*L+k*D
    ok=ok and (separate or ((c+k-1)//k)*(P+y)>q*((k*gamma+3)*P+D))
    p=sb._read(W,H,a,b,False,1)
    assert bool(p)==ok
    stats['generic tests']+=1
    if not ok:
        return
    stats['passed comparisons']+=1
    stats['vacant gaps' if separate else 'average gaps']+=1
    stats['positive quotient']+=bool(gamma)
    assert (p.k,p.z,p.q,p.beta,p.gamma,p.T,p.y,p.tau)==(k,z,q,beta,gamma,T,y,tau)
    raw_area=W*H//(a*b)
    assert W*H-p.upper*a*b>=D*F+b*(E+p.extra+1)
    assert W*H-(p.upper+1)*a*b<=D*F+b*(E+p.extra)
    assert p.upper<=raw_area
    if k<=beta:
        geometry((W,H,a,b),p.lower,(p.grid_at(i) for i in range(p.slots)))
        stats['generic layouts']+=1
    else:
        assert p.lower==0 and not p.slots
    if a<2200:
        phases(p,separate)
    budget(p)


def phases(p,separate):
    a,b,k,T,D,L=p.a,p.b,p.k,p.T,p.D,p.L
    K=(k*b-L)//a
    lam=D%a
    pure=[s for s in range(D) if k*s%a>=k*lam]
    assert len(pure)==p.gamma*(a-k*lam)
    for turn in range(1,k*T):
        assert (k*(turn*b-D))%a==a+turn*L-k*lam
        assert k*p.E<=(k*(turn*b-D))%a
        stats['short winds']+=1
    d=rng.randint(1,p.y)
    t=rng.randint(0,p.y-d)
    # A cut-out block in the lifted line. Its start and end need not be physical.
    N=(k*T*b-D-t-d)//a
    ell=rng.randrange(N+1)
    r=rng.randrange(ell,N+1)
    start,end=ell*a+t,r*a+t+d
    assert 0<=start<end<=k*T*b-D
    sites=defaultdict(list)
    for i in range(1,k*T):
        s0=(i*b-t)%a
        assert (s0<=lam)==(i%k==0)
        for j,s in enumerate(range(s0,D+1,a)):
            col=i*b-s
            if start<=col<end:
                sites[i%k,j].append(col)
    assert len(sites)<=k*p.gamma+1
    got=[]
    for row in sites.values():
        assert len(row)<=T and all(y-x==K*a for x,y in zip(row,row[1:]))
        got.extend(row)
    actual=[x for x in range(start,end,a) if x%b>=b-D]
    assert sorted(got)==actual
    stats['sites']+=len(got)
    neg=sorted([d,a-1]+[(d-j*b)%a for j in range(1,k)])
    occupied=set()
    if separate:
        occupied={(i*b-D+s-start)%a for i in range(1,k*T) for s in range(D)}
    weights=[0]*a
    weights[0]=1
    for x in neg:
        weights[x]=-1
    for l,h in zip(neg,neg[1:]):
        assert h-l-1>=a//k-L
        eligible=[j for j in range(l+1,h) if j not in occupied]
        assert eligible
        weights[eligible[0]]=1
    assert sum(weights[:d])==1 and sum(weights)==0
    running=0
    for v in weights:
        running+=v
        assert running in (0,1)
    stats['sign systems']+=1
    stats['sign positions']+=a


def budget(p):
    """Compare binary search against direct testing, including the first failure."""
    if p.gamma or p.z<2*p.k*p.T:
        assert p.extra==0
        return
    k,y,L,T,tau=p.k,p.y,p.L,p.T,p.tau
    c=(p.z-p.beta+k-1)//k
    for amount in range(L+1):
        V=k*T+amount//tau
        R=2*V*amount
        stop=(V>p.z or y<=2*R or p.b<=p.D+p.F+p.E+amount
              or L<=p.E+amount or L<=k*(y+tau+amount)
              or L<=y+(k+3)*R+1
              or (V>k*T and c*(L+k*y-2*k*R)<=k*p.q*p.D))
        if stop:
            assert p.extra==amount-1
            stats['searched budgets']+=1
            stats['strict positive budgets']+=amount>1
            return
    raise AssertionError('no stop before L')


def shifted(k,T,q,delta):
    """Artificial enlarged blocks used to check the shifted indices directly.

    These local phase examples exercise the geometric argument. No global
    packing at the excluded count is assumed.
    """
    v=k*T+delta
    M=2*v*delta
    y=(k+5)*M+3
    L=2*k*y+1
    z=k*((k+2)*T*q+1)-1
    a=z*L+k
    b=a+(a+L)//k
    D=T*L-y
    E=k*T
    F=q*L-1
    H=(z+q*k+k)*b-F
    w=D*pow(b,-1,a)%a
    W=(q*w+2)*b-D
    p=sb.bounds(W,H,a,b)
    assert p and p.extra>=delta
    budget(p)
    C=(z-k+k-1)//k
    for turn in range(E+1,v+1):
        val=(turn-E)*L+k*y
        assert val-a < -2*k*M and C*val>k*q*D+2*k*M*C
        stats['discarded turns']+=1
    K=(k*b-L)//a
    d=y+rng.randint(-M,M)
    N=T*K*a+d
    # A sparse set of exceptional residues, including end effects.
    exceptional={0,b-D,b-1}
    while len(exceptional)<delta+3:
        exceptional.add(rng.randrange(b))
    bad=set(rng.sample(sorted(exceptional),delta))
    holes=[x for r in bad for x in range(r,N,b)]
    unsafe={x%a for x in holes}
    u=len(holes)
    assert u<=M and u<d
    s=next(i for i in range(d) if i not in unsafe)
    sites=[x for x in range(s,N,a) if x%b>=b-D]
    assert len(sites)>=4 and len(sites)<=T
    assert all(Y-X==K*a for X,Y in zip(sites,sites[1:]))
    assert all(x%b not in bad for x in sites)
    b0=next(j for j in range(1,u+2) if a-j not in unsafe)
    h=next(j for j in range(k*u+1)
           if all((d+j-index*b)%a not in unsafe for index in range(k)))
    up=s+b0
    down=d+h-s
    assert up+down<L
    neg=sorted([(d+h-j*b)%a for j in range(k)]+[a-b0])
    assert neg[0]==d+h and neg[-1]==a-b0
    assert not set(neg)&unsafe
    # Bound the quotient and offset of special columns in the chosen block.
    anchor=sites[1]
    i0=anchor//b
    t0=anchor%b
    last=(N+D-1)//b
    lo=k*s-i0*L+k*(b-D-t0)
    hi=k*s+(last-1-i0)*L+k*(b-1-t0)
    assert lo<=-k*L and hi>=k*L and a-hi+lo>k*(u+1)
    pos=[s]
    for i in range(k):
        phase=next(g for g in range((i*a+hi)//k+1,(i*a+a+lo+k-1)//k)
                   if g not in unsafe)
        assert neg[i]<phase<neg[i+1]
        # No special position in the whole block projects there.
        assert all(x%b<b-D for x in range(phase,N,a))
        pos.append(phase)
    signs=sorted([(g,1) for g in pos]+[(g,-1) for g in neg])
    assert sum(weight for x,weight in signs if x<d)==1
    assert [weight for x,weight in signs]==[1,-1]*(k+1)
    inside=[x for x in sites if up<=x and x+down<N]
    assert len(sites)-len(inside)<=2
    for x in inside:
        assert x-up>=0 and x+down<N
        assert (x-up)%a not in unsafe
        assert (x+down)%a not in unsafe
    for X,Y in zip(inside,inside[1:]):
        assert Y+down-k*b<=X-up
        for j in range(1,k):
            mid=Y+down-j*b
            assert 0<=mid<N and mid%a in neg and mid%b not in bad
    for j in range(k*(len(inside)-1)):
        end=inside[-1]-up-j*b
        assert end>=0 and end%b not in bad and end-b>=inside[0]+down-b
    stats['shifted systems']+=1
    stats['exceptional columns']+=u
    stats['shifted signs']+=len(signs)
    stats['nontrivial shifts']+=int(b0!=1 or h>0 or s>0)


def main():
    opening=7474,721,55,61
    file=Path(__file__).with_name('signed-1605.bits')
    assert file.read_bytes()==sb.encode(*opening).encode('ascii')
    check(opening,1605,True)
    geometry(opening,1605,((0,0,55,61,131,1),(7230,0,61,55,4,2),
                           (0,61,61,55,118,12),(7199,111,55,61,5,10)),True)
    for k,gamma,q,t in product((1,2,3,5),(0,1,2),(2,3,7),(0,1,9)):
        T=4*k*gamma+5+t
        W,H,a,b,n=family(k,T,q,gamma,max(gamma,int(k>1)),0,t,T+2*t)
        for g,flip,swap in ((1,False,False),(11,True,True)):
            A,B=(H,W) if flip else (W,H)
            u,v=(b,a) if swap else (a,b)
            data=A*g+g-1,B*g+g//2,u*g,v*g
            check(data,n,g==1 and n<12000)
    for q in range(3,25):
        for h in range(q+1):
            W,H,a,b,n=interval(q,1+(h%5),h,h%3)
            check((W,H,a,b),n)
            stats['interval boards']+=1
    print('Direct',dict(stats),flush=True)
    for _ in range(1600):
        k=rng.randint(1,5)
        generated(k,rng.randint(4,13),rng.randint(1,6),rng.randint(0,3),
                  rng.randint(1,4),rng.randint(1,18),rng.choice((1,k,k+1,2*k)))
    print('Arithmetic',dict(stats),flush=True)
    for k,T,q,delta in product((1,2,3,5),(5,8,13),(1,3,6),(1,2,3,4)):
        shifted(k,T,q,delta)
    print('Shifted',dict(stats),flush=True)
    for bits in (10,24,51,89,151):
        x=1<<bits
        *data,n=family(x,4*x*x+5,x,x,x,x,x)
        p=sb.bounds(*data)
        assert p and p.upper==p.lower==n and p.slots==3*x+3
        assert sb.verify_bits(*data,n,sb.encode(*data))
        A,B,a,b=data
        for i in (0,1,2,p.slots//2,p.slots-3,p.slots-2,p.slots-1):
            X,Y,u,v,c,r=p.grid_at(i)
            assert {u,v}=={a,b} and min(c,r)>0
            assert X>=0 and Y>=0 and X+c*u<=A and Y+r*v<=B
            stats['sparse grid queries']+=1
        stats['large words']+=1
        stats['largest count bits']=n.bit_length()
    print('Complete',dict(stats))


if __name__=='__main__':
    main()

