"""Exact congruence lifting by positive definite Toeplitz completion."""

from collections import Counter
from itertools import product
from cosines import table

if not __debug__: raise SystemExit('Run with assertions enabled.')
J=10**6

def require(q):
    if not q:raise ArithmeticError('invalid determinant step')


def enumerate_negative(d):
    scale,edge=75,-1
    out=[];seen=Counter()
    e=[0]*d
    def go(k,prev,det,nums):
        seen[k]+=1
        if k==d:
            out.append(tuple(e));return
        w=sum(e[k-i]*nums[i]for i in range(1,k)if e[k-i])
        if k==1:opts=(edge,)
        elif k>d//2:opts=(e[d-k],)
        else:opts=(-1,0,1)
        for a in opts:
            t=scale*(prev*a-w)
            require(abs(t)!=det)
            if abs(t)>det:continue
            h,r=divmod((det-t)*(det+t),prev)
            require(not r and h>0)
            L=[0]*(k+1)
            L[k]=t
            for i in range(1,k):
                if nums[i]or nums[k-i]:
                    L[i],r=divmod(det*nums[i]-t*nums[k-i],prev)
                    require(not r)
            e[k]=a
            go(k+1,det,h,L)
            e[k]=0
    go(1,1,167,[0])
    return out,seen


# Eisenstein integers in basis (1,omega)
def norm(x):a,b=x;return a*a-a*b+b*b
def conj(x):return (x[0]-x[1],-x[1])
def mul(x,y):
    a,b=x;c,d=y
    return (a*c-b*d,a*d+b*c-b*d)
def minus(x,y):return x[0]-y[0],x[1]-y[1]
def scale(k,v):return k*v[0],k*v[1]
def div(x,q):
    a,b=x
    assert a%q==b%q==0
    return a//q,b//q

def hermitian(m,real):
    # P=a+b omega is divisible by 1-omega and |P| < 167/m.
    values=[(a,b)for a,b in product(range(-9,10),repeat=2)
            if (not real or not b)and not (a+b)%3 and norm((a,b))*m*m<167**2]
    assert (167*2)**2<3*(m*10)**2
    zero=(0,0)
    occ=[zero]*37
    v=Counter()
    def run(k,den,D,B):
        v[k]+=1
        if k==37:raise ArithmeticError(occ)
        s=zero
        for j in range(1,k):
            if occ[k-j]!=zero:s=minus(s,mul(occ[k-j],B[j]))
        for q in (values if k<=18 else [conj(occ[37-k])]):
            if k==1 and q==zero:continue
            if k==18 and 2*q[0]-q[1]+sum(2*a-b for a,b in occ[1:18]):continue
            t=scale(m,minus(scale(den,q),scale(-1,s)))
            N=D*D-norm(t)
            assert N!=0
            if N<0:continue
            assert N%den==0
            A=[zero]+[div(minus(scale(D,B[i]),mul(t,conj(B[k-i]))),den)for i in range(1,k)]+[t]
            occ[k]=q
            run(k+1,D,N//den,A)
            occ[k]=zero
    run(1,1,167,[zero])
    return len(values),sum(v.values()),max(v),max(v.values())

def third(m):
    # Paired cubic periods. Work in units of 1e-6.
    c=table()
    assert m==25 and len(c)==333
    C=[];W=[]
    for i in range(11):
        t=[9*(pow(2,i,37)*a%37)for a in (1,10,26)]
        C.append(3*sum(c[j]for j in t))
        W.append(sum(c[(j+111)%333]-c[(j-111)%333]for j in t))
    tested=0;left=0;right=0;ok=[]
    for u in product(range(-4,5),repeat=5):
        a=u+(-sum(u),)
        if abs(a[5])>4:continue
        tested+=1
        slack=[167*J//m+600+sum(x*y for x,y in zip(a,C[j:j+6]))for j in range(6)]
        if min(slack)<0:continue
        left+=1
        choices=[]
        for i,x in enumerate(a):
            choices.append([y for y in range(-7,8)if (x-y)%2==0 and
                    (9*x*x+3*y*y)*m*m<4*167**2])
        for b in product(*choices):
            right+=1
            if all(abs(sum(x*y for x,y in zip(b,W[j:j+6])))<=s for j,s in enumerate(slack)):
                ok.append((a,b))
    print('periods',m,tested,left,right,len(ok),ok[:5],flush=True)
    return ok


def check():
    for d,size in ((3,3),(9,32),(37,721),(111,3030),(333,13991)):
        words,seen=enumerate_negative(d)
        first=[[i*x for i,x in enumerate(e[:d//2+1])if x]for e in words]
        assert first==([[-1],[-1,2,-3]] if d==9 else [[-1]])
        assert all(sum(e)==-2 for e in words)
        assert sum(seen.values())==size
        print('real',d,size,max(seen.values()),first,flush=True)
    for m,real,want in ((49,False,(13,3206,20,282)),(25,True,(5,2589,35,274))):
        actual=hermitian(m,real)
        assert actual==want
        print('hermitian',m,actual,flush=True)
    assert third(25)==[((0,)*6,(0,)*6)]


if __name__=='__main__':
    check()
