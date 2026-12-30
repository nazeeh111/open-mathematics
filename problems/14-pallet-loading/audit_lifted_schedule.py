"""Independent small-table, interval-sweep and large-index checks for the lift."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

import crossing_times as times
import lifted_schedule as lift

OPENING=(133217147,1661884,11303,11223,1745252)


def make(h,z,d,m,*,eta=None,u=1,small=0,mu=1,nu=1,g=1):
    """Construct a five-field input by the two simultaneous inverse congruences."""
    R=2*z-h
    assert gcd(h,z)==1
    T=(m*(z-h)+3)*R-z
    if eta is None:
        eta=(d*z+1)//2
    assert m*eta%d==0
    gamma=m*eta//d+u
    assert gcd(gamma,eta)==gcd(eta,mu)==gcd(mu,nu)==1
    r=d*R
    E=r*gamma+eta
    e=g*E
    K=d*e*R*T
    base=small or K+1
    t=base+(mu*pow(gamma,-1,eta)-base)%eta
    t+=eta*((-eta*pow(nu,-1,mu)-t)*pow(eta,-1,mu)%mu)
    J=(gamma*t-mu)//eta
    b=r*J+t
    a=(nu*b+E)//mu
    Z=a*J
    assert J>0 and E==mu*a-nu*b and (Z+1)%b==0 and gcd(a,b)==1
    W=(m*(z-h)+4)*a*b-d*(R+T)*Z-r
    H=g*(R*mu*a+T*nu*b)
    n,rem=divmod(W*H-K,a*b)
    assert rem==0 and min(W,H)>=max(a,b)
    assert r*(Z+1)<a*b and R*mu*g<b and T*nu*g<a
    assert d*R+e*T<a and d*T+e*R<b
    return W,H,a,b,n


def arithmetic(stats):
    for h in range(1,13):
        for z in range(3*h+1,4*h+4):
            if gcd(z,h)!=1:continue
            for d,m in product(range(1,10),range(16)):
                l=Fraction(-(-d*z//2),d)
                if z-l>2*h+1 or (l*m).denominator>1:continue
                R=2*z-h
                q=m*(z-h)+3
                exact=l/(1+m*l)
                assert (q-1)*z//(z-h)==m*z+2
                for offset in (-1,0,1):
                    value=exact+Fraction(offset,10**8)
                    ok=times.enough_time(q,R,z,d,value.numerator,value.denominator)
                    assert ok==(offset>=0)
                    stats["arithmetic comparisons"]+=1


def dense(z,h,d,m):
    """Expand the older block construction directly. No indexed calls here."""
    R=2*z-h
    D=z-h
    q=m*D+3
    l=Fraction((d*z+1)//2,d)
    rows=[]
    cols=[]
    remaining=R
    checkpoints=[]
    for step in range(z):
        S=sum(v for row,level,v in rows)
        assert S==0 if step==0 else S%z==(-step*h)%z
        outgoing=0 if step==z-1 else S+D if S<=2*h else S-h
        if outgoing==0:
            off=[z,z,z]
        elif outgoing<D:
            off=[outgoing,z,z]
        elif outgoing<z:
            off=[outgoing-l,l,z,z] if len(rows)==2 else [outgoing-l,l,z]
        else:
            off=[l,outgoing-l,z]
        add=len(off)-len(rows)
        rows=[(i,0,0) for i in range(remaining-add,remaining)]+rows
        remaining-=add
        enter=[v for i,lev,v in rows]
        levels=[lev for i,lev,v in rows]
        inc=[v-w for v,w in zip(off,enter)]
        assert sum(inc)==R and min(inc)>=0 and enter==sorted(enter)
        # Select the least next level allowed by the spacing and the entering row.
        levels2=[1]
        for i in range(1,len(rows)):
            b=off[i-1]-enter[i]
            assert b>=0
            n=levels2[-1]+(-(-(m+1/l)*b//1))
            levels2.append(int(max(levels[i]+1,n)))
        # The prescribed final level may exceed this minimum for a zero increment.
        levels2[-1]=q
        assert max(levels2)<=q and all(y>x for x,y in zip(levels,levels2))
        for i in range(1,len(rows)):
            assert (levels2[i]-levels2[i-1])*l >= (m*l+1)*(off[i-1]-enter[i])
        checkpoints.append(len(cols))
        def single(i):
            v=[0]*R
            v[rows[i][0]]=R
            cols.append(v)
        for prior in sorted(set(levels),reverse=True):
            for w in range(prior+1,q+1):
                for i in range(len(rows)):
                    if levels[i]==prior and w<levels2[i]:
                        single(i)
        for i in range(len(rows)-1):
            x=sum(inc[:i+1])
            v=[0]*R
            v[rows[i][0]],v[rows[i+1][0]]=R-x,x
            cols.append(v)
        for w in range(1,q+1):
            for i in range(len(rows)):
                if off[i]==z and w>levels2[i]:
                    single(i)
        rows=[(row,v,o) for (row,_,_),v,o in zip(rows,levels2,off) if o<z]
    assert not rows and remaining==0 and len(cols)==q*R-z
    return cols,checkpoints+[len(cols)]


def check_table(z,h,d,m,stats):
    table=lift.Table(z,h,d,m)
    R,T=table.R,table.T
    cols,edges=dense(z,h,d,m)
    assert edges==[table.start(k) for k in range(z+1)]
    prior=[0]*R
    last=[(0,0)]*R
    for j,col in enumerate(cols):
        total=0
        lev=0
        f=0
        for i,value in enumerate(col):
            H=prior[i]+total+value
            layer=-(-H//R)
            offset=layer*R-H
            assert 0<=offset<=z and layer>=lev and (offset*d).denominator==1
            assert (layer-lev)*table.l >= (f-offset)*(m*table.l+1)
            assert last[i][0]<=layer and last[i][1]<=offset
            if R*T<=2000 or i in (0,R-1,(3*j)%R) or j in edges:
                want=(value,prior[i],total,layer,offset)
                assert table.cell(i+1,j+1)==want
                stats["indexed cells"]+=1
            lev,f=layer,offset
            last[i]=(layer,offset)
            total+=value
            prior[i]+=value
            stats["dense cells"]+=1
        assert total==R
    assert prior==[T]*R
    stats["dense tables"]+=1


def inspect_geometry(args,stats):
    W,H,a,b,n=args
    p=lift.decide(*args)
    assert p and lift.verify(*args,p)
    assert (p.W,p.H,p.a,p.b)==args[:4]
    layout=p.layout()
    assert layout.n==n
    # Compute the two permutations of grids directly from the table.
    q=-(-p.T//p.R)
    z=q*p.R-p.T
    h=2*z-p.R
    m=(q-3)//(z-h)
    cols,_=dense(z,h,p.d,m)
    P=[0]*p.R
    xcuts={}
    ycuts={}
    for j,col in enumerate(cols,1):
        Q=0
        for i,v in enumerate(col,1):
            c=P[i-1]+Q+v
            layer=-(-c//p.R)
            x=layer*a*b-p.d*c*p.Z-p.d*(Q+v)
            y=x+p.d*v
            assert x.denominator==y.denominator==1
            xcuts[i,j],ycuts[i,j]=int(x),int(y)
            Q+=v
            P[i-1]+=v
    boxes=[]
    def put(l,r,y,w,v,t,kind,i,j):
        assert r>=l and (r-l)%w==0
        num=(r-l)//w
        assert layout.grid(kind,i,j)==(l,y,num,t,w,v)
        if num:
            boxes.append((l,y,num,t,w,v))
    for i in range(1,p.R+1):
        for j in range(p.T+1):
            put(ycuts.get((i,j),0),xcuts.get((i,j+1),W),
                (p.R-i)*p.m0*a+j*p.n0*b,b,a,p.m0,"M",i,j)
    for j in range(1,p.T+1):
        for i in range(p.R+1):
            put(xcuts.get((i,j),0),ycuts.get((i+1,j),W),
                (p.R-i)*p.m0*a+(j-1)*p.n0*b,a,b,p.n0,"C",i,j)
    events=[]
    at=0
    for k,(x,y,num,t,w,v) in enumerate(boxes):
        X,Y=x+w*num,y+t*v
        assert 0<=x<X<=W and 0<=y<Y<=H
        events.extend(((x,1,k,y,Y),(X,0,k,y,Y)))
        if k%max(1,len(boxes)//17)==0 or k+1==len(boxes):
            for local in {0,num*t//2,num*t-1}:
                got=layout.tile(at+local+1)
                expect=x+w*(local%num),y+v*(local//num),w,v
                assert got==expect
                stats["exact tile comparisons"]+=1
        at+=num*t
    assert at==n
    active={}
    for X,flag,k,y,Y in sorted(events):
        if not flag:
            assert active.pop(k)==(y,Y)
            continue
        active[k]=(y,Y)
        bottom=0
        for low,high in sorted(active.values()):
            assert bottom<=low
            bottom=high
    assert not active
    stats["geometric replays"]+=1
    stats["grids"]+=len(boxes)


def original(stats):
    yes=make(1,6,1,2,small=421)
    no=make(1,5,1,1,eta=8,u=3,small=1001)
    assert yes==OPENING and times.decide(*yes) is None
    neg=next(times._plans(*no))[0]
    assert (neg.a*neg.b-neg.R*neg.d*neg.Z)*7>=5*neg.Z
    print("Opening and rounding-only exclusion",yes,no)
    samples=[yes,make(1,7,1,3),make(2,9,3,3),make(1,5,2,2),
             make(3,14,1,1),make(1,6,2,2,eta=7,mu=2,nu=3,g=3)]
    for args in samples:
        inspect_geometry(args,stats)
    for args,expected in [(v,True) for v in samples]+[(no,False)]:
        W,H,a,b,n=args
        for g,flip,swap in product((1,17),(False,True),(False,True)):
            w,h=W*g+g-1,H*g+g//2
            sides=(b*g,a*g) if swap else (a*g,b*g)
            actual=((h,w) if flip else (w,h))+sides+(n,)
            cert=lift.decide(*actual)
            assert cert==lift.decide(*actual,fractional=True)
            stats["original decisions"]+=1
            if expected:
                assert cert and lift.verify(*actual,cert)
                bits=lift.encode(*actual,cert)
                assert sum(lift.read(*actual,x) is not None for x in ("00","01","10","11"))==1
                assert lift.read(*actual,bits)==cert
                for k in (1,n):
                    x,y,dx,dy=cert.tile(k)
                    assert (dx,dy) in (sides,sides[::-1])
                    assert 0<=x<x+dx<=actual[0] and 0<=y<y+dy<=actual[1]
            else:
                assert cert is False
    cert=lift.decide(*yes)
    for bad in (True,None,0,1.5,"","0","02","001",("0","0")):
        assert lift.read(*yes,bad) is None
    for bad in (True,None,cert._replace(W=True),cert._replace(T=cert.T+1),
                cert._replace(transpose=0),tuple.__new__(lift.Plan,(10,))):
        assert not lift.verify(*yes,bad)
    for k in (-1,0,True,1.0,yes[-1]+1):
        try:
            cert.tile(k)
        except IndexError:
            continue
        raise AssertionError(k)
    for exponent in (9,31):
        d=2**exponent
        h=d+1
        z=4*h+2
        R=2*z-h
        T=(d*(z-h)+3)*R-z
        eta=d*z//2
        e=d*R*(eta+1)+eta
        K=d*e*R*T
        args=make(h,z,d,d,small=1+eta*(K+1))
        cert=lift.decide(*args)
        assert cert and lift.read(*args,lift.encode(*args,cert))==cert
        layout=cert.layout()
        print("Bit lengths at",exponent,[v.bit_length() for v in args],
              "R,T,q",cert.R.bit_length(),cert.T.bit_length(),layout.table.q.bit_length())
        for pos in (1,args[-1]//2,args[-1]):
            x,y,w,v=layout.tile(pos)
            assert 0<=x<x+w<=args[0] and 0<=y<y+v<=args[1]
            assert (w,v) in (args[2:4],args[3:1:-1])
            stats["large queries"]+=1


def main():
    stats=Counter()
    arithmetic(stats)
    for h in range(1,5):
        for z in range(3*h+1,4*h+4):
            if gcd(z,h)!=1:continue
            for d,m in ((1,0),(1,2),(2,2),(3,3),(5,1)):
                l=Fraction((d*z+1)//2,d)
                if z-l<=2*h+1 and (m*l).denominator==1:
                    check_table(z,h,d,m,stats)
    print("Tables",dict(stats))
    original(stats)
    print("Total",dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
