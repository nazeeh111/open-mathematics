"""Lower examples for the spectral bounds on integer error vectors."""
from math import gcd
from cosines import table

MATRIX = {
    1: ((49,36),(49,26)),
    73: ((25,21),(19,16)),
    10: ((25,18),(21,16)),
    121: ((27,27),(21,17)),
    211: ((26,26),(21,17))
}
N = 333
J = 10**6


def crt(r,j):
    return (37*r + 297*j) % N


def witness(h, absolute, axes):
    f = [0]*N
    if not h:
        k=37 if absolute else 1
        l=111 if absolute else 2
        m=55 if absolute else 74
        for i in (1,-1):
            f[k*i]=1 if absolute else -1
            f[l*i]=-f[k*i]
        return m,f
    m=MATRIX[h][absolute][axes]-1
    X=(1,-1,0)
    Y=(-1,1,0)
    def block(t,j,x):
        for l,v in enumerate(x):
            i=crt(t+3*l,j)
            assert not f[i] and i
            f[i]=f[-i]=v
    def triple(t,j,x):
        for k in (1,10,26):block(t,k*j,x)
    if not axes and (h in (1,73,10) or absolute):
        if h==1:
            block(0,1,(0,1,-1))
        elif h==73:
            block(0,1,(-2,1,1))
            block(0,2**8 if absolute else 2,(2,-1,-1))
        elif absolute:
            triple(0,1,(0,-1,1))
        else:
            for i,(a,b) in enumerate(zip((-1,0,0,0,1,0),(-1,2,0,0,1,2))):
                triple(0,2**i,(a,(b-a)//2,-(a+b)//2))
    elif h==1:
        block(1,1,X)
        block(1,-1 if absolute else 18,Y)
    elif h==73:
        for s in (1,-1):
            block(1,s,X)
            if absolute:block(1,s*2**8,Y)
            else:
                block(1,10*s,(0,1,-1))
                block(1,11*s,(-1,0,1))
    elif h==10:
        triple(1,1,X)
        triple(1,2**(3 if absolute else 5),Y)
    else:
        g=1 if h==121 else 2
        for i in range(3):block(1,10**i,[X[(k-g*i)%3] for k in range(3)])
    return m,f


def check():
    cs=table()
    for h in (0,*MATRIX):
        for absolute in range(2):
            for axes in range(2 if h else 1):
                m,f=witness(h,absolute,axes)
                assert f[0]==sum(f)==0 and any(f)
                assert all(f[i]==f[-i] for i in range(N))
                if h:
                    assert all(f[i*h%N]==f[i] for i in range(N))
                    assert all(sum(f[j::d])==0 for d in (9,111) for j in range(d))
                if axes:assert not any(f[j] for j in range(N) if gcd(j,N)>1)
                supp=[(i,t) for i,t in enumerate(f) if t]
                z=[sum(cs[k*i%N]*t for i,t in supp) for k in range(N)]
                bound=max(map(abs,z)) if absolute else -min(z)
                excess=167*J-m*(bound+sum(map(abs,f)))
                print('witness',h,absolute,axes,m,bound,excess,flush=True)
                assert excess>0

if __name__=='__main__':
    if not __debug__:raise SystemExit("Run with assertions enabled.")
    check()
