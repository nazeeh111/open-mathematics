"""Exact length-ten control for the five-tap equality and both residual supports."""
from itertools import product

A = (-1,1,1,1,-1,1,-1,1,1,-1)
B = (-1,1,1,-1,-1,-1,-1,-1,-1,1)
# Gaussian lifts of (1,0,0,1,0,4,1,0,0,2) for i -> 2 mod 5.
H = ((1,0),(0,0),(0,0),(1,0),(0,0),(-1,0),(1,0),(0,0),(0,0),(0,1))


def check(a,b,h):
    n,d=len(a),len(h)-1
    assert len(b)==n and all(x in (-1,1) for x in a+b)
    assert all(sum(a[j]*a[j+s]+b[j]*b[j+s] for j in range(n-s))==0
               for s in range(1,n))
    assert sum(x*x+y*y for x,y in h)==5
    out=[]
    for k in range(n+d):
        x=y=0
        for j,(u,v) in enumerate(h):
            if 0<=k-d+j<n:
                x+=a[k-d+j]*u
                y+=a[k-d+j]*v
            if 0<=k-j<n:
                x+=b[k-j]*v
                y-=b[k-j]*u
        # Divide by 2-i, the prime over five for this chosen root.
        u,v=2*x-y,x+2*y
        assert u%5==v%5==0
        out.append((u//5,v//5))
    for k in range(n):
        values=out[k::n]
        assert all(sum(abs(z[j]) for z in values)==1 for j in (0,1))
        assert all(sum(sum(s*z[j] for s,z in zip(signs,values))**2 for j in (0,1))==2
                   for signs in product((-1,1),repeat=len(values)))
    return tuple(out)


if __name__=='__main__':
    print('ordinary residual after division by 2-i:',check(A,B,H))
