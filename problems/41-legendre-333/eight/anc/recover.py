"""Recover the sparse signed word from two exact squared Fourier magnitudes.

Coordinates are given in the paper's integral bases. No numerical phase
estimation is used. The positive controls test the reconstruction map on
arbitrary placements of eight sites. They are not Legendre pairs.
"""
from functools import cache
from itertools import product
from random import Random
import margins

if not __debug__:raise RuntimeError('Enable assertions.')


def lags(x):
    assert len(x)==333
    c=margins.ac(x)
    return [[c[(37*r+297*d)%333] for d in range(37)] for r in range(9)]


def power(c,m):
    # Use the nonconstant columns z^1,...,z^36 as basis at 37. Eliminate
    # the last third of the rows by Phi_9 or Phi_3.
    assert m in (3,9)
    def a(t,j):return sum(c[h][j]for h in range(t,9,m))
    def b(t,j):return a(t,j)-a(t%(m//3)+2*(m//3),j)
    return [[b(t,j)-b(t,0) for j in range(1,37)]for t in range(2*m//3)]


def signature(q):
    # Summation leaves a multiple of three from the deleted rows.
    d=[0]+[sum(t) for t in zip(*q)]
    return tuple((v-sum(d))%3 for v in d)


@cache
def catalogue():
    seen={}
    for k,p,m,_,_ in margins.prescribed_codes():
        n=tuple(p[:4].count(j)-p[4:].count(j) for j in range(37))
        c=margins.ac(n)
        for h in range(1,19):
            key=tuple(c[i*h%37]%3 for i in range(37))
            assert key not in seen
            seen[key]=(k,n,h)
    assert len(seen)==252
    return seen


def recover_lags(full,mixed):
    k,n,h=catalogue()[signature(full)]
    assert signature(full)==signature(mixed)
    # The coordinate map j -> h*j places the column signs as in the
    # catalogue, with reversal already absorbed if the original h was
    # the negative of the chosen representative.
    step=pow(h,-1,37)
    P=[i for i,t in enumerate(n)if t]
    missing=next(i for i in range(1,37) if all((j+i)%37 not in P for j in P))

    def decode(q,sums):
        b=[[0]+list(row)for row in q]
        cut=len(q)//2
        a=[[0]*37 for _ in range(3*cut)]
        for j in range(37):
            for i in range(cut):
                u=b[i][j*step%37]-b[i][missing*step%37]
                v=b[i+cut][j*step%37]-b[i+cut][missing*step%37]
                z,r=divmod(sums[i][j]-u-v,3)
                assert r==0
                a[i][j]=z+u
                a[i+cut][j]=z+v
                a[i+2*cut][j]=z
        return a
    short=decode(mixed,[margins.ac(n)])
    return k,n,h,decode(full,short)


def moments(n,c):
    # Unknowns are column first moments in Z/9. Translation sets the
    # moment of a chosen singleton to zero. Pivot only on units.
    sites=[i for i,a in enumerate(n)if a]
    anchor=next(j for j in sites if abs(n[j])==1)
    positions=[j for j in sites if j!=anchor]
    mat=[[n[(j-d)%37]-n[(j+d)%37] for j in positions]+[sum(i*r[d]for i,r in enumerate(c))]
         for d in range(1,19)]
    for i in range(len(positions)):
        k=next(j for j in range(i,18) if mat[j][i]%3)
        mat[i],mat[k]=mat[k],mat[i]
        u=pow(mat[i][i],-1,9)
        mat[i]=[v*u%9 for v in mat[i]]
        for j in range(18):
            if i!=j:mat[j]=[(v-mat[j][i]*w)%9 for v,w in zip(mat[j],mat[i])]
    assert not any(v%9 for row in mat[len(positions):] for v in row)
    ans={j:mat[i][-1] for i,j in enumerate(positions)}
    ans[anchor]=0
    return ans


def recover(full,mixed):
    k,n,h,c=recover_lags(full,mixed)
    u=moments(n,c)
    x=[0]*333
    for j,e in enumerate(n):
        if abs(e)==1:x[(37*e*u[j]+297*j)%333]=e
    if abs(n[0])>1:
        assert n[0]>1 and all(abs(y)<=1 for y in n[1:])
        j=next(t for t in range(1,37) if n[t] and not n[-t])
        v=lags(x)
        for r in range(9):x[37*((n[j]*u[j]-r)%9)]=n[j]*(c[r][j]-v[r][j])
    assert sum(map(abs,x))==8 and set(x)=={-1,0,1} and lags(x)==c
    assert tuple(sum(x[i::37])for i in range(37))==n
    return k,h,x


def verify():
    rng=Random(333)
    count=0
    assert len(catalogue())==252
    for k,p,m,_,_ in margins.prescribed_codes():
        for trial in range(3):
            x=[0]*333
            for j in sorted(set(p)):
                units=rng.sample(range(9),p.count(j))
                if k==0 and j==0 and not trial:units=[0,3,6]
                for i in units:x[(37*i+297*j)%333]=1 if j in p[:4]else -1
            h=(1,5,36)[trial]
            shift=rng.randrange(333)
            y=[-x[(i+shift+297*(h-1)*i)%333]for i in range(333)]
            c=lags(y)
            a,b=power(c,9),power(c,3)
            label,unit,z=recover(a,b)
            assert k==label and unit==min(h,37-h)
            # Undo the column permutation used by the decoder. In the
            # ambiguous orientation the result is a simultaneous reversal.
            t=[z[(37*i+297*unit*i)%333]for i in range(333)]
            assert any(all(y[i]==e*t[(u*i+r)%333] for i in range(333))
                       for r,e,u in product(range(333),(-1,1),(-1,1)))
            count+=1
    print('Distinct column signatures',len(catalogue()),'recovered test words',count)


if __name__=='__main__':verify()
