if not __debug__:
    raise SystemExit("enable assertions")
from fractions import Fraction as F
from bisect import bisect_right
from collections import Counter
from pathlib import Path
import random
random.seed(274978)
M,K,U,T=50,9000,10**9,401
mesh={}
for line in Path("levels.txt").read_text().splitlines():
    i,*a=map(int,line.split())
    assert len(a)==4*T
    mesh[i]=a
hvals=list(map(int,Path('../h.txt').read_text().split()))
# Construct the concave envelope by the largest outgoing chord,
# taking ties at the far endpoint.
corners=[0]
while corners[-1]<1680:
    i=corners[-1]
    p=i+1
    for j in range(p+1,1681):
        if (hvals[j]-hvals[i])*(p-i)>=(hvals[p]-hvals[i])*(j-i): p=j
    corners.append(p)
def H(q):
    if q>=21:return F(hvals[-1],U)
    x=q*80
    a=bisect_right(corners,x)
    l,r=corners[a-1:a+1]
    return (hvals[l]*(r-x)+hvals[r]*(x-l))/((r-l)*U)
def space(level,j,z):
    if j==0:return F(0)
    x=(z+4)*M
    a=mesh[level]
    if x<=0:return F(a[j*T],U)
    if x>=400:return F(a[j*T+400],U)+z-4
    i=int(x)
    l=j*T+i
    return (a[l]*(1+i-x)+a[l+1]*(x-i))/U
def Uj(t,j,z):
    a=K*t
    i=int(a)
    v=space(i,j,z)
    return v if a==i else (1+i-a)*v+(a-i)*space(i+1,j,z)
def drift(t,j,y):return F(3,2)-j+(F(1,2)-t)*y
counts=Counter()
slack=[None,None]
def test(n,r,j,z,q):
    h=F(1,n); v=(r-1)*h; t=r*h
    y=min(q,F(21))
    lhs=Uj(t,j,z)
    dz=h*drift(t,j,y)
    one=Uj(v,j,z+dz)+h*(30*H(y)-y*(Uj(v,j,z)-Uj(v,j-1,z)))
    zq=z+h*drift(t,j,q)
    full=30*h*H(q)+(1-q*h)*Uj(v,j,zq)+q*h*Uj(v,j-1,zq)
    cost=h*h*y*(F(3,2)+y/2)+F(5,2)*h*(q-y)
    for k,diff in enumerate((lhs-one,lhs+cost-full)):
        assert diff>=0,(k,n,r,j,z,q,diff)
        if slack[k] is None or diff<slack[k]:slack[k]=diff
    counts['total']+=1
    if z>4 or z<-4:counts['extension']+=1
    if q>21:counts['clipped']+=1
    if int(K*v)<K*v<int(K*v)+1<K*t:counts['time crossings']+=1
    if z*M//1!=(z+dz)*M//1:counts['spatial crossings']+=1
for n in [9000,9001,9011,17293,19991,65537,10**9+7]:
    h=F(1,n)
    visits={1,n}
    for level in mesh:
        if level-1 in mesh and level+1 in mesh:
            visits.add((n*level)//K+1)
    for r in sorted(visits):
        t=h*r
        for j in range(1,4):
            for q in (F(0),F(1,160),F(random.randrange(1,21*161),161),F(21),F(2101,100),F(n)):
                c=drift(t,j,min(q,21))
                knot=F(random.choice([-200,200,random.randint(-199,199)]),M)
                test(n,r,j,knot-c*h/3,q)
                test(n,r,j,F(random.randrange(-4500,4501),1000),q)
print(dict(counts))
print('minimum slack in step and in full bound',*(float(x) for x in slack))
