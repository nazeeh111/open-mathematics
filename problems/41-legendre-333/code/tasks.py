"""Generate small finite-field joins for the remaining period targets."""
from functools import cache
from pathlib import Path
import sys
from periods import candidates37, evaluate, factors, force, order, positive_norm


def root(p,d):
    assert (p-1)%d==0
    for i in range(2,p):
        r=pow(i,(p-1)//d,p)
        if r!=1:
            return r
    raise ValueError("no root")


@cache
def eta(p):
    """Sums of a primitive 37th root over the twelve orbits of size 3."""
    if order(p)==1:
        x=root(p,37)
        e=[pow(x,k,p) for k in range(37)]
    else:
        assert order(p)==3
        # t^3 = m*t+c. Choose a cubic with no root.
        m=int(p%3==2)
        if m:
            vals={(i**3-i)%p for i in range(p)}
            c=next(i for i in range(p) if i not in vals)
        else:
            c=next(i for i in range(2,p) if pow(i,(p-1)//3,p)!=1)
        def mul(x,y):
            a,b,d=x
            r,s,t=y
            return ((a*r+c*(b*t+d*s))%p,(a*s+b*r+c*d*t+m*(b*t+d*s))%p,
                    (a*t+b*s+d*r+m*d*t)%p)
        def power(a,n):
            r=(1,0,0)
            while n:
                if n%2:
                    r=mul(r,a)
                a=mul(a,a)
                n//=2
            return r
        for i in range(1,p):
            x=power((i,1,0),(p**3-1)//37)
            if x!=(1,0,0):
                break
        assert power(x,37)==(1,0,0) and x!=(1,0,0)
        # The orbits in question are precisely Frobenius orbits.
        def trace(y):
            return (3*y[0]+2*m*y[2])%p
        return tuple(trace(power(x,pow(2,i,37))) for i in range(12))
    return tuple(sum(e[pow(2,i+12*j,37)] for j in range(3))%p for i in range(12))


def scalar(v,p,k):
    """Return two coefficients in the basis 1, omega, at z -> z^(2^k)."""
    e=eta(p)
    return tuple(sum(v[i%4+j]*e[(i+k)%12] for i in range(12))%p for j in (0,4))


def parameters(t):
    n=positive_norm(t,4)
    p=max(p for p,e in factors(n) if p!=3 and order(p) in (1,3))
    # If p is 2 mod 3, both components must vanish. Using only the first
    # component of the chosen factor is enough to filter.
    for r in range(4):
        u,v=scalar(t,p,r)
        if p%3==1:
            a=root(p,3)
            for w in (a,a*a%p):
                if (u+v*w)%p==0:
                    return p,r,w,w*w%p
        elif u==v==0:
            return p,r,0,0
    raise ValueError((t,n,p))


def extra37(path,q):
    """Read energy 37/613 cases. For A=delta-chi rotations by even powers
    of 2 on B cover all relative orientations (odd powers for delta+chi).
    """
    assert q[:2] in ((-157,-158),(-158,-157))
    answers=set()
    for row in Path(path).read_text().splitlines():
        a,b=(tuple(map(int,x.split())) for x in row.split('|'))
        if a!=(1,)+(-1,1)*6 or b[0]!=1:
            continue
        for j in range(int(q[0]==-158),12,2):
            y=b[1+j:]+b[1:1+j]
            answers.add(y)
    return sorted(answers)


def jobs(path,source):
    for line in Path(source).read_text().splitlines()[1:]:
        i,*a=map(int,line.split('|')[0].split())
        q,t=evaluate(tuple(a))
        p,r,w,v=parameters(t)
        d=force(positive_norm(q,2),False)
        yy=candidates37()[q] if d==9 else extra37(path,q)
        assert yy
        for j,y in enumerate(yy):
            # y is a vector on the twelve nonzero orbits. Its center is 1.
            assert sum(y)==0 and len(y)==12 and len({s%3 for s in y+(1,)})>1
            assert all(abs(s)<=9 and s%2 for s in y)
            arr=[1]*37
            for k in range(36):
                arr[pow(2,k,37)]=y[k%12]
            n=sum(s*s for s in arr)
            for k in range(12):
                assert sum(s*arr[(h+2**k)%37] for h,s in enumerate(arr))==n+4*q[k%4]
            yield (i,j,*a,*y,p,r,w,v,*eta(p))


if __name__=="__main__":
    for row in jobs(sys.argv[1],sys.argv[2]):
        print(*row)
