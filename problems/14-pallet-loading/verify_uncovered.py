"""Replay for Uncovered corners and boundary profiles in pallet loading.

Run with Python 3.10+ and assertions enabled. Each flag checks a necessary
condition. Passing every flag does not imply feasibility.
"""
from fractions import Fraction as F
from math import gcd
from itertools import product,combinations
from corner_bounds import conditions as test

if not __debug__:
    raise RuntimeError("Enable assertions")


def lower_grids(info):
    """Eight physical grids for the two example families, in original order."""
    a,b,t,p,q,h,l,W,H=(info[k] for k in ('a','b','t','p','q','h','l','W','H'))
    P=a*b
    F0=a*l
    S=F0+1
    T=P-F0
    E=a*(t*l%b)
    R=b*(t*h%a)
    V=P-E
    J=E+(p-1)*P
    assert b*h==S and R-E==t and R+V==P+t
    assert H==F0+R+q*P and W==S+E+p*P
    table=[
      (0,0,F0,S+p*P,a,b),
      (0,S+p*P,P+R,E,b,a),
      (F0,0,H-F0,J,b,a),
      (P+R,J,F0+(q-1)*P,S+P,a,b),
      (F0,J,T,S,a,b),
      (F0+T,J,R,S-1,b,a),
      (F0,J+S,T-1,V,b,a),
      (F0+T,J+S,R,V,b,a)]
    return [(y,x,height,width,v,u) for x,y,width,height,u,v in table]


def verify_physical(info,grids,literal=False):
    """Use only physical dimensions, orientation and separation."""
    a,b,W,H,N,t=(info[k] for k in ('a','b','W','H','N','t'))
    count=0
    rect=[]
    for x,y,width,height,u,v in grids:
        assert {u,v}=={a,b} and width%u==height%v==0
        X=x+width;Y=y+height
        assert 0<=x<X<=W and 0<=y<Y<=H
        count+=(width//u)*(height//v)
        rect.append((x,y,X,Y))
    for (x,y,X,Y),(s,r,S,T) in combinations(rect,2):
        assert max(x,s)>=min(X,S) or max(y,r)>=min(Y,T)
    assert count==N-1 and W*H-count*a*b==a*b+t
    if literal:
        rows=[0]*H
        for x,y,width,height,u,v in grids:
            for i in range(x,x+width,u):
                mask=((1<<u)-1)<<i
                for j in range(y,y+height,v):
                    for r in range(j,j+v):
                        assert rows[r]&mask==0
                        rows[r]|=mask
        assert sum(row.bit_count() for row in rows)==count*a*b
    return count


def instance(n,kind):
    if kind=='corner':
        assert n>=80
        j=(5*n*n+7)//8
        info=test(5*j+2,5*j+7,5*j,n,n)
        assert info['m']==2*j
        expected='corners'
    else:
        assert kind=='profile' and n>=16 and n%4==0
        m=9*n*n//8+3*n//4+1
        h=m*m
        info=test(3*h-1,3*h+2,3*m+2,n,n)
        assert info['m']==m
        expected='vertical strips'
    flags=info['flags']
    assert info['B0']==info['C0']==0 and info['D0']==info['m']-n
    assert not flags[expected]
    assert all(v for k,v in flags.items() if k not in
               ('corners','vertical strips','horizontal strips'))
    if kind=='profile':assert flags['corners']
    count=verify_physical(info,lower_grids(info))
    return info,count


def main():
    for kind,n0 in [('corner',80),('profile',16)]:
        for n in [n0,128,1024,2**(2**10),2**(2**13)]:
            info,count=instance(n,kind)
            if n==n0:print(kind,info,'exact optimum',count,flush=True)
            print(kind,'period bits',n.bit_length(),'optimum bits',count.bit_length(),flush=True)
    boards=tiles=checks=0
    for a,b in product(range(3,17),repeat=2):
        if gcd(a,b)!=1:continue
        for e,f in product((-1,1),repeat=2):
            for t in {1,min(a,b)-2}:
                for p,q in [(2,100),(100,2),(51,51)]:
                    info=test(a,b,t,p,q,e,f)
                    assert all(info['flags'].values()),info
                    checks+=1
                if e==f==1 and max(a,b)<=10:
                    info=test(a,b,t,1,1)
                    if b*info['h']-a*info['l']==1:
                        tiles+=verify_physical(info,lower_grids(info),True)
                        boards+=1
    print('wide tests',checks,'literal lower boards',boards,'tiles',tiles,flush=True)
    checks=0
    for k,M,N in product(range(3,16),(1,3,8,64),(1,3,8,64)):
        p,q=2*(k-1)*(M+1)-3,2*(k-1)*(N+1)-3
        m=2*k*k*M*N-k*(M+N)+1
        t=k*m+2
        info=test(k*(t+2)-1,k*(t+3)-1,t,p,q)
        assert info['m']==m and all(info['flags'].values()),info
        checks+=1
    print('reciprocal-step cases',checks,flush=True)
    print('PASS')
if __name__=='__main__':main()
