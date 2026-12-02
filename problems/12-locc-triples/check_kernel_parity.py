"""Compute a hyperplane section of the left-kernel map over the rationals."""
from check_zero_count import (Q, Real, ONE, ZERO, frame_chart, matmul, householder,
                            diagonal, exterior_rotation)
from itertools import combinations



def rref(rows, cols):
    rows = [list(row) for row in rows]
    for j in range(cols):
        i = next(i for i in range(j,len(rows)) if rows[i][j])
        rows[j],rows[i] = rows[i],rows[j]
        rows[j] = [v/rows[j][j] for v in rows[j]]
        for i,row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [x-row[j]*y for x,y in zip(row,rows[j])]
    return rows


def det(matrix):
    rows = [list(row) for row in matrix]
    d = Q(1)
    for j in range(len(rows)):
        k = next((k for k in range(j,len(rows)) if rows[k][j]),None)
        if k is None:return Q(0)
        if k!=j:
            rows[j],rows[k]=rows[k],rows[j]
            d=-d
        d*=rows[j][j]
        for i in range(j+1,len(rows)):
            a=rows[i][j]/rows[j][j]
            for l in range(j+1,len(rows)):
                rows[i][l]-=a*rows[j][l]
    return d


def mv(m,x):
    return [sum(a*b for a,b in zip(row,x)) for row in m]


def pencil(t,u):
    return (1-3*t+26*u,t-11*u,u)


def table(R,q):
    radical=Real(Q(0),Q(1),1-q*q)
    weights = [ONE,radical]*3
    # x are rationalized coordinates of the physical left kernel w=diag(weights)x.
    h=(1,-2,3,4,2,1)
    restricted=[]
    for m in R:
        rational=[[m[j][i]*weights[j]/weights[i] for j in range(6)] for i in range(6)]
        assert all(x.b==0 for row in rational for x in row)
        restricted.append([[row[j].a-h[j]*row[5].a for j in range(5)] for row in rational])
    # Twenty-one samples determine each bivariate quintic. The six
    # independent highest terms reduce every monomial of degree five.
    low=[(j-i,i) for j in range(5) for i in range(j+1)]
    high=[(5-i,i) for i in range(6)]
    mon=high+low
    rows=[]
    for t,u in mon:
        p=pencil(t,u)
        m=[[sum(p[k]*restricted[k][i][j] for k in range(3))
            for j in range(5)] for i in range(6)]
        rows.append([Q(t**a*u**b) for a,b in mon]+[det(m[:i]+m[i+1:]) for i in range(6)])
    values=rref(rows,len(mon))
    polys=list(zip(*(row[len(mon):] for row in values)))
    rules=rref(polys,6)
    def mono(a,b):
        if (a,b) in high:
            return [-x for x in rules[high.index((a,b))][6:]]
        return [Q((a,b)==m) for m in low]
    # Matrices act on polynomial coefficient columns in the 15-element basis.
    T=list(zip(*(mono(a+1,b) for a,b in low)))
    U=list(zip(*(mono(a,b+1) for a,b in low)))
    e=mono(0,0)
    cols=[]
    v=e
    for _ in range(15):
        cols.append(v)
        v=mv(T,v)
    system=[[*a,x,y] for a,x,y in zip(zip(*cols),v,mv(U,e))]
    sol=rref(system,15)
    f=[-row[15] for row in sol]+[Q(1)]
    g=[row[16] for row in sol]
    return f,g,polys,mon


def evalpoly(f,x):
    v=0
    for c in reversed(f):v=v*x+c
    return v


def divroot(f,x):
    g=[Q(0)]*(len(f)-1)
    carry=f[-1]
    for i in reversed(range(len(g))):
        g[i]=carry
        carry=f[i]+x*carry
    assert not carry
    return g


def remainder(a,b):
    a=a[:]
    while len(a)>=len(b):
        k=len(a)-len(b)
        c=a[-1]/b[-1]
        for i,x in enumerate(b):a[i+k]-=c*x
        while a and not a[-1]:a.pop()
    return a


def check_graph(f,g,polys,mon):
    # Independently substitute u=g(t) in all six minors modulo f.
    powers = [[Q(1)]]
    for _ in range(5):
        product = [Q(0)]*(len(powers[-1])+len(g)-1)
        for i,a in enumerate(powers[-1]):
            for j,b in enumerate(g):
                product[i+j] += a*b
        powers.append(remainder(product,f))
    for poly in polys:
        result = [Q(0)]*21
        for c,(i,j) in zip(poly,mon):
            for k,x in enumerate(powers[j]):
                result[i+k] += c*x
        assert not any(remainder(result,f))


def sturm(f):
    seq=[f,[i*x for i,x in enumerate(f) if i]]
    while len(seq[-1])>1:
        new=remainder(*seq[-2:])
        assert new
        seq.append([-x/abs(new[-1]) for x in new])
    return seq


def main():
    q=Q(51164507,107033232)
    data=frame_chart(matmul(householder((-3,1,-1,-2)),householder((4,4,-4,3))),q,1)
    R=[diagonal((ONE,)*6)]+[exterior_rotation(*s) for s in data]
    f,g,polys,mon=table(R,q)
    check_graph(f,g,polys,mon)
    sturm(f)  # Squarefree before removing nodes: all 15 points are simple.
    for i,j in combinations(range(3),2):
        for s in [-1,1]:
            p=[0,0,0];p[i]=1;p[j]=s
            d=p[0]+3*p[1]+7*p[2];t=Q(p[1]+11*p[2],d)
            assert evalpoly(g,t)==Q(p[2],d)
            f=divroot(f,t)
    print('residual degree',len(f)-1,flush=True)
    seq=sturm(f)
    def variation(signs):
        return sum(a*b<0 for a,b in zip(signs,signs[1:]))
    cs=[p[-1] for p in seq]
    n=variation([a*(-1)**(len(p)-1) for a,p in zip(cs,seq)])-variation(cs)
    print('real',n,flush=True)
    grid=[Q(i,256) for i in range(-2048,2049)]
    roots=[]
    for left,right in zip(grid,grid[1:]):
        s=evalpoly(f,left)
        if s*evalpoly(f,right)>=0:continue
        for k in range(150):
            mid=(left+right)/2
            if s*evalpoly(f,mid)>0:left=mid
            else:right=mid
        roots.append((left,right))
    assert len(roots)==n==1
    from check_zero_count import interval, Interval, sqrt_enclosure, squared_score
    from check_endpoint import solve
    rad=sqrt_enclosure(interval(1-q*q))
    matrices=[[[interval(x.a)+x.b*rad for x in row] for row in m] for m in R]
    for lo,hi in roots:
        t=Interval(lo,hi);u=evalpoly(g,t)
        p=(interval(1)-3*t+26*u,t-11*u,u)
        m=[[sum(a*r[j][i] for a,r in zip(p,matrices)) for j in range(6)] for i in range(6)]
        w=solve([row[:5] for row in m[:5]],[-row[5] for row in m[:5]])+(interval(1),)
        value=squared_score(matrices,w,0,1)
        assert value.lo>Q(14015,10000) and value.hi<Q(14017,10000)
        for m in R:
            assert all(m[j][i] == (m[i][j] if (i+j)%2==0 else -m[i][j])
                       for i in range(6) for j in range(6))
        print("Unique real section zero has squared score in (1.4015, 1.4017) on both sides.")
    # The projection center is the negative signed node for the diagonal gate.
    # Rule out both of its limiting kernel axes on the successful circle.
    from check_endpoint import inverse
    B = list(zip(*matrices[2]))
    a,b,c = B[5][4],B[5][5]-B[4][4],-B[4][5]
    disc = b*b-4*a*c
    assert disc.lo>0
    for sign in (-1,1):
        slope=(-b+sign*sqrt_enclosure(disc))*inverse(2*a)
        axis=(interval(0),)*4+(slope,interval(1))
        assert squared_score(matrices,axis,0,2).lo>1
    print("Both real axes at the projection center are supercritical.")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    main()
