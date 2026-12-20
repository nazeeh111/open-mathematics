"""Two exact checks on elements V of Z[zeta_333] with V*conj(V)=167^2."""
from collections import defaultdict
from itertools import product

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

P=167


def forms(e,unit):
    """Values of the six basis vectors in the variables a,b,x,y,u,v."""
    w=pow(3,6*unit,1999)
    assert pow(w,333,1999)==1 and pow(w,111,1999)!=1 and pow(w,9,1999)!=1
    out=[0]*6
    for h in range(36):
        eta=pow(w,(1<<h)*37,1999)
        z=pow(w,(1<<h)*9,1999)
        c=pow(eta,3,1999)
        t=[1,1+2*c,2*eta,2*eta*c,2*eta**2,2*eta**2*c]
        for i in range(6):out[i]=(out[i]+e**h*z*t[i])%1999
    return out


def modular(e):
    q=1999
    assert all(q%i for i in range(2,45))
    norms=defaultdict(list)
    for x,y in product(range(-16,17),repeat=2):
        norms[x*x-x*y+y*y].append((x,y))
    f=[(forms(e,j),forms(e,-j))for j in (1,38)]
    totals=[0,0,0]
    good=[]
    for a,b in product(range(-P,P+1),range(-98,99)):
        if (a+b)%2==0:continue
        cost=a*a+111*b*b if e==1 else 37*a*a+3*b*b
        n,r=divmod(P**2-cost,148)
        if n<0 or r:continue
        for i in range(n+1):
            for (x,y),(u,v) in product(norms[i],norms[n-i]):
                w=(a,b,x,y,u,v)
                totals[0]+=1
                for k,(l,m) in enumerate(f,1):
                    s=sum(c*d for c,d in zip(w,l))
                    t=sum(c*d for c,d in zip(w,m))
                    if (s*t-P**2)%q:break
                    totals[k]+=1
                else:good.append(w)
    return totals,good


def basis_products(e):
    """Return the z^1 coefficient of every product B_i * conj(B_j).
    Use eta^0,...,eta^5 and z^1,...,z^36 as integral basis indices.
    """
    powers=[pow(2,t,333)for t in range(36)]
    assert len(set(x%37 for x in powers))==36
    # A term z^0 has coefficient -1 at z^1.
    pairs=[(r,s,e**(i+j)*(-1 if (r-s)%37==0 else 1))
           for i,r in enumerate(powers)for j,s in enumerate(powers)
           if (r-s)%37 in (0,1)]
    def multiply(i,j):
        v=[0]*6
        for r,s,k in pairs:
            h=(r*i-s*j)%9
            if h>=6:
                v[h-6]-=k
                v[h-3]-=k
            else:v[h]+=k
        return v
    return [[multiply(i,j) for j in range(6)] for i in range(6)]


def coefficients(e):
    # Use P(eta)=sum_{i<6} c_i eta^i. Only c_0 is odd.
    mat=basis_products(e)
    g=[[v[3]-2*v[0] for v in row]for row in mat]
    assert all(g[i][j]+g[j][i]==0 for i in range(6)for j in range(6)if (i-j)%3)
    target=2*P**2
    def choices(i):
        j=i+3
        a,b,d=g[i][i],g[i][j]+g[j][i],g[j][j]
        # Complete the square independently in each coordinate.
        assert a>0 and 4*a*d>b*b
        l=0
        while (l+1)**2*(4*a*d-b*b)<=4*d*target:l+=1
        m=0
        while (m+1)**2*(4*a*d-b*b)<=4*a*target:m+=1
        res=defaultdict(list)
        for c in range(-l,l+1):
            if c%2!=int(i==0):continue
            for h in range(-m,m+1):
                if h%2:continue
                n=a*c*c+b*c*h+d*h*h
                if n<=target:res[n].append((c,h))
        return res
    f,h,k=map(choices,range(3))
    steps=0
    good=[]
    # The z^1 coefficient is -167^2 in the constant coordinate and
    # zero otherwise. Use only these necessary equations.
    checks=[]
    for t in range(6):
        v=[]
        for i in range(6):
            for j in range(i+1):
                coef=mat[i][j][t]+(0 if i==j else mat[j][i][t])
                if coef:v.append((i,j,coef))
        checks.append((v,-P**2 if t==0 else 0))
    for n,left in f.items():
        for r,mid in h.items():
            last=k.get(target-n-r,())
            for (a,d),(b,u),(c,v) in product(left,mid,last):
                w=(a,b,c,d,u,v)
                steps+=1
                for row,rhs in checks:
                    if sum(s*w[i]*w[j]for i,j,s in row)!=rhs:break
                else:good.append(w)
    return steps,good


def verify():
    for e,expected in [(1,[97298,34,2]),(-1,[82656,12,0])]:
        ans=[(-167,0,0,0,0,0),(167,0,0,0,0,0)]if e==1 else []
        totals,a=modular(e)
        n,b=coefficients(e)
        assert totals==expected and n==totals[0]
        assert sorted(a)==sorted(b)==ans
        print('Norm equation',e,totals,n,ans,flush=True)


if __name__=='__main__':verify()
