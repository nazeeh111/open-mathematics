"""Independent check using a single explicit field containing both roots."""
from math import isqrt,gcd
from itertools import product

if not __debug__:
    raise SystemExit("Run with assertions enabled")

P=(1<<252)|(1<<15)|1
N=(1<<252)-1


def remainder(x,f):
    while x.bit_length()>=f.bit_length():
        x^=f<<(x.bit_length()-f.bit_length())
    return x


def coprime(x,f):
    while x:
        f,x=x,remainder(f,x)
    return f==1


def square(a):
    return remainder(int('0'.join(bin(a)[2:]),2),P)


def times(a,b):
    t=0
    while b:
        if b&1:t^=a
        b>>=1
        a<<=1
    while t>>252:
        high=t>>252
        t=(t&N)^high^(high<<15)
    return t


def exp(a,b):
    t=1
    for bit in bin(b)[2:]:
        t=square(t)
        if bit=='1':t=times(a,t)
    return t


def checks():
    x=2
    for i in range(1,253):
        x=square(x)
        if i in (36,84,126):
            assert coprime(x^2,P)
    assert x==2
    for base in range(2,100):
        z=exp(base,N//333)
        if exp(z,111)!=1 and exp(z,9)!=1:
            break
    assert exp(z,333)==1
    for theta0 in range(2,100):
        theta=exp(theta0,N//43)
        if theta!=1:break
    assert exp(theta,43)==1
    for k in range(6):
        g=exp(z,38**k%333)
        a=0
        for c in bin(0x1128331283)[2:]:
            a=times(a,g)^int(c)
        if a==0:break
    assert a==0 and (base,theta0,k)==(3,2,5)
    print('base',base,'theta',theta0,'k',k,flush=True)
    roots=[1]
    for i in range(332):roots.append(times(roots[-1],g))
    expchar={}
    for j in range(6):
        for u in range(36):
            expchar[pow(2,u,333)*pow(38,j,333)%333]=pow(7,j,43)
    assert len(expchar)==216
    blocks=[1]*43
    for i in range(1,43):
        w=exp(theta,i)
        for r,h in expchar.items():
            k=pow(i*h,-1,43)
            blocks[k]=times(blocks[k],1^times(w,roots[r]))
    v=1
    for j in range(1,43):
        v=times(v,exp(blocks[j],j))
    log=exp(v,N//43)
    assert log==exp(theta,24)
    print('direct binary character',hex(log),24,flush=True)


def convolution(a,b):
    return [sum(x*b[(j-k)%9]for k,x in enumerate(a))for j in range(9)]


def det(a):
    if not a:return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:]for r in a[1:]])for j,x in enumerate(a[0]))


def powers(u):
    # Multiplication in the real basis 1, r+r^-1, r^2+r^-2.
    basis=[[1]+[0]*8]+[[int(j in (k,9-k))for j in range(9)]for k in (1,2)]
    v=list(map(sum,zip(*[[a*x for x in b]for a,b in zip(u,basis)])))
    matrix=[]
    for a in basis:
        c=convolution(v,a)
        matrix.append([c[i]-c[3 if i==0 else 4]for i in range(3)])
    norm=det(matrix)
    if norm<=0:return False
    if sum(matrix[i][i]for i in range(3))<=0:return False
    if sum(matrix[i][i]*matrix[j][j]-matrix[i][j]*matrix[j][i]for i in range(3)for j in range(i))<=0:return False
    return any((a:=4*norm-3*j*j)>=0 and isqrt(a)**2==a for j in range(isqrt(4*norm//3)+2))


def candidates():
    v=[]
    for t in range(1,84):
        if t%3!=1:continue
        for a,b,c in product(range(-4,5),range(-2,3),range(-2,3)):
            if not 56<=t+a<=111:continue
            k=t+37*a
            if not 0<k<167:continue
            # Discard a nonpositive second coefficient before the norm test.
            if min(k,167-k)**2<=37**2*(b*b+c*c-b*c):continue
            if powers([k,37*b,37*c]) and powers([167-k,-37*b,-37*c]):
                v.append((t,k,b,c))
    print('all orientations',v,flush=True)
    assert len(v)==15
    grouped={}
    for t,k,b,c in v:grouped.setdefault((t,k),set()).add((b,c))
    assert {k:len(v)for k,v in grouped.items()}=={
        (55,92):3,(64,64):1,(67,67):1,(67,104):3,(70,107):3,(73,110):3,(76,76):1}
    for w in grouped.values():
        assert w in ({(0,0)},{(0,1),(1,0),(-1,-1)})


def project_check():
    # An independent list of all ordered triples before using any residues.
    vals={}
    for a,b in product(range(-21,22,2),repeat=2):
        c=1-a-b
        if not a<=b<=c<=21:continue
        w=((a-c)//2,(b-c)//2)
        energy=w[0]**2-w[0]*w[1]+w[1]**2
        vals.setdefault(energy,set()).add(w)
    def size(t):
        # Gcd of subgroup orders in the cyclic group of order 36.
        h=36
        for p in range(2,t+1):
            if t%p or any(p%j==0 for j in range(2,p)) or p==37:continue
            order=next(i for i in range(1,37)if pow(p,i,37)==1)
            if p%3==2 and order%2==0:order//=2
            h=gcd(h,order)
        return h
    choices={((a-c)//2,(b-c)//2)for a,b,c in product((-3,-1,1,3),repeat=3)}
    def fit(v,T):
        h=size(T)
        return any((r-v[0])%h==0 and (p-v[1])%h==0 for r,p in choices)
    rows=[]
    for e in sorted(vals):
        if e>=84 or 167-e not in vals:continue
        for x,y in product(vals[e],vals[167-e]):
            for t in range(e%37,167,37):
                if t and fit(x,t) and fit(y,167-t):rows.append((e,t))
    assert rows==[(43,43),(64,101),(64,138)]
    # Work with the possible increments of each norm. The three-letter
    # lists are joined on totals and costs. Test the full products.
    H=[[pow(2,j+9*i,37)for i in range(4)]for j in range(9)]
    for h in (0,1):
        L=[(a,b)for a,b in choices if (a+b)%3==h and a*a+b*b-a*b<=9-8*h]
        d={}
        for r in product(L,repeat=3):
            s=sum(x for x,y in r),sum(y for x,y in r),sum(x*x-x*y+y*y for x,y in r)
            if s[2]<=9-6*h:d.setdefault(s,[]).append(r)
        count=0
        for u,w in product(d,repeat=2):
            v=tuple(a-s-t for a,s,t in zip((-2,-1,9),u,w))
            if v not in d:continue
            for a,b,c in product(d[u],d[w],d[v]):
                count+=1
                A=[1]*37;B=[-2]*37
                for places,x in zip(H,a+b+c):
                    for j in places:A[j],B[j]=x
                # Twice a real coefficient of the cyclic norm.
                def p(j):
                    return sum(r*(2*A[i-j]-B[i-j])+t*(2*B[i-j]-A[i-j])
                               for i,(r,t) in enumerate(zip(A,B)))
                assert p(0)==86 and any(p(j)for j in range(1,37))
        assert count==1260
    print('order 111 checked by gcd, triple joins and trace products')


def verify():
    project_check()
    candidates()
    checks()


if __name__=='__main__':
    verify()
