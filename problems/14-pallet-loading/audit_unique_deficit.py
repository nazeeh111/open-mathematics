"""Independent direct and long-index checks of the unique-height criterion."""
from itertools import product
from collections import Counter
from math import gcd
from unique_deficit import solve


def check(W,H,a,b,n,plan):
    boxes=[plan.grid(i) for i in range(plan.size())]
    count=0
    for i,(x,y,u,v,w,h) in enumerate(boxes):
        assert x>=0 and y>=0 and x+u<=W and y+v<=H
        assert (w,h) in ((a,b),(b,a)) and u%w==v%h==0 and min(u,v)>0
        assert all(x+u<=r or r+p<=x or y+v<=s or s+q<=y for r,s,p,q,_,_ in boxes[:i])
        count+=u*v//(w*h)
    assert count==n


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable assertions.')
    cases=Counter()
    for a in range(3,15):
        for b in range(3,15):
            if gcd(a,b)!=1:
                continue
            p=a*b
            for k in range(1,min(a,b)):
                fac=[i for i in range(1,k+1) if k%i==0]
                for r,u in product(fac,repeat=2):
                    if r%u and u%r:
                        continue
                    w=(u*pow(a,-1,b)%b)*a+(-r*pow(b,-1,a)%a)*b
                    h=(k//u*pow(a,-1,b)%b)*a+(-(k//r)*pow(b,-1,a)%a)*b
                    for j in (0,1,3):
                        W=w+j*p
                        n,rem=divmod(W*h-k,p)
                        assert not rem
                        if n<=0:
                            continue
                        try:
                            f=solve(W,h,a,b,n)
                        except ValueError:
                            cases['outside']+=1
                            continue
                        if f is not None:
                            check(W,h,a,b,n,f)
                            cases['transposed' if f.flip else 'plain']+=1
                        else:
                            cases['excluded']+=1
    print('Small parameters',dict(cases))
    for t in (1,2,3,16,64,256,1024,2048):
        m=2**t
        a,b=m+3,m+2
        for j in [0,m]:
            W=a+m*b+j*a*b
            H=m*a+b
            n=(m+1)**2+j*H
            f=solve(W,H,a,b,n)
            assert f.size()==3*m+1+2*int(j>0)
            assert f.grid(0)==(0,0,a,b,a,b)
            assert f.grid(3*m)==(a+(m-1)*b,0,b,m*a,b,a)
            if j:
                assert f.grid(3*m+2)==(a+m*b,m*a,j*a*b,b,a,b)
            if t<=3:
                check(W,H,a,b,n,f)
    print('16 indexed examples including an index of', (3*m+2).bit_length(),'bits')


if __name__=='__main__':
    main()
