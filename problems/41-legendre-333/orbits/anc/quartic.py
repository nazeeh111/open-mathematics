"""Use the order-19 symbol at degree four in the rotating-column test."""
from itertools import product

p=31
def symbol():
    # F_(31^2) = F_31[D], D^2=3. Store a+Db as (a,b).
    a=[1]+[0]*18
    b=[0]*19
    u,v=25,2
    assert pow(3,15,p)==p-1 and pow(5,3,p)==1
    for k in range(18):
        for r in (1,-1):
            w=pow(5,r,31)
            for i in range(1,19):
                e=r*pow(i*pow(17,k,19),-1,19)%19
                c=w*w%p
                for _ in range(e):
                    A=[(a[j]-w*(u*a[j-i]+3*v*b[j-i])+c*a[(j-2*i)%19])%p for j in range(19)]
                    B=[(b[j]-w*(u*b[j-i]+v*a[j-i])+c*b[(j-2*i)%19])%p for j in range(19)]
                    a,b=A,B
        u,v=(u*u+3*v*v-2)%31,2*u*v%31
    assert (u,v)==(25,2) and not any(b)
    def times(x,y):
        return [sum(x[i]*y[j-i] for i in range(19))%p for j in range(19)]
    assert [pow(31,j,19)==1 for j in range(1,7)]==[False]*5+[True]
    y=[1]+[0]*18
    for bit in bin((31**6-1)//19)[2:]:
        y=times(y,y)
        if bit=='1':y=times(y,a)
    assert y==[int(i==9)for i in range(19)]
    assert pow(17,9,19)==1 and pow(17,12,19)!=1
    ok=[z for z in product((-1,1),repeat=3) if not sum(e*pow(17,12*i,19) for i,e in enumerate(z))%19]
    assert all(len(set(z))==1 for z in ok)
    # (Z^2-tZ+1)(Z^2-t^31 Z+1)
    f=[1,-50,2+25**2-12,-50,1]
    def vanish(k):
        v=[0]*k+[1];v[0]-=1
        while len(v)>4:
            h=v.pop()
            for i in range(-4,0):v[i]=(v[i]-h*f[i+4])%p
        return not any(v)
    assert not vanish(1) and vanish(37) and pow(31,2,37)==36
    return a
def rule(F):
    assert dict(F)[31]==4 and len(dict(F))==len(F)
    for q,e in F:
        if q==31:continue
        g={pow(q,i,111)for i in range(36)}
        assert 10 in g or 110 in g
    symbol()
    return 'degree four'
