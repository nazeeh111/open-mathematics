"""A square quadratic system for a weighted singular-vector equilibrium."""
from exact import SCALE, RADIUS, need, Interval, transpose

# Each term (c,i,j) means c*z[i]*z[j]. The entry at -1 means one.
# The first four rows are lower triangular. A missing variable equals zero.


def variables(active):
    iterator=iter(range(30+8*len(active)))
    a=[[next(iterator) if j<=i else None for j in range(4)] for i in range(7)]
    t=next(iterator)
    u=[[next(iterator) for _ in range(4)] for _ in active]
    v=[[next(iterator) for _ in range(4)] for _ in active]
    b=[next(iterator) for _ in range(7)]
    need(next(iterator,None) is None,'index mismatch')
    return a,t,u,v,b


def equations(active):
    a,t,u,v,b=variables(active)
    eq=[]
    for row in a:
        eq.append([(1,i,i) for i in row]+[(-1,-1,-1)])
    eq.append([(1,i,i) for row in u for i in row]+[(-1,-1,-1)])
    for k,s in enumerate(active):
        for j,i in enumerate(s):
            eq.append([(1,a[i][l],u[k][l]) for l in range(4)]+[(-1,t,v[k][j])])
        for l in range(4):
            eq.append([(1,a[i][l],v[k][j]) for j,i in enumerate(s)]+[(-1,t,u[k][l])])
    for i in range(7):
        for l in range(min(i+1,4)):
            eq.append([(-1,b[i],a[i][l])]+
                      [(1,v[k][s.index(i)],u[k][l]) for k,s in enumerate(active) if i in s])
    return [[term for term in row if None not in term] for row in eq]


def unpack(x,active):
    a,t,u,v,b=variables(active)
    get=lambda i:0 if i is None else x[i]
    rows=lambda w:[[get(i) for i in row] for row in w]
    return rows(a),x[t],rows(u),rows(v),[x[i] for i in b]


def system(eq,x):
    """Values scaled by SCALE^2, derivatives by SCALE."""
    n=len(eq)
    need(len(x)==n and all(type(t) is int for t in x),'wrong center')
    z=x+[SCALE]
    f=[]
    jac=[]
    for row in eq:
        f.append(sum(c*z[i]*z[j] for c,i,j in row))
        d=[0]*n
        for c,i,j in row:
            if i>=0:
                d[i]+=c*z[j]
            if j>=0:
                d[j]+=c*z[i]
        jac.append(d)
    return f,jac


def inverse_guess(j):
    """Approximate inverse of j/SCALE. No accuracy assumption. Check the defect below."""
    n=len(j)
    a=[row+[SCALE*int(i==k) for k in range(n)] for i,row in enumerate(j)]
    for k in range(n):
        i=max(range(k,n),key=lambda r:abs(a[r][k]))
        a[i],a[k]=a[k],a[i]
        p=a[k][k]
        need(p,'singular approximate Jacobian')
        a[k]=[v*SCALE//p for v in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[k]:
                z=row[k]
                a[i]=[u-z*v//SCALE for u,v in zip(row,a[k],strict=True)]
    return [row[n:] for row in a]


def contract(active,x):
    eq=equations(active)
    f,j=system(eq,x)
    r=inverse_guess(j)
    cols=[[(k,v) for k,v in enumerate(col) if v] for col in transpose(j)]
    for i,row in enumerate(r):
        correction=abs(sum(a*b for a,b in zip(row,f,strict=True)))
        need(2*correction<RADIUS*SCALE**2,'large residual')
        defect=sum(abs((SCALE**2 if i==l else 0)-sum(row[k]*v for k,v in col))
                   for l,col in enumerate(cols))
        # Each quadratic monomial changes the row sum of the derivative by at most 2*radius.
        variation=2*RADIUS*sum(abs(x)*len(p) for x,p in zip(row,eq,strict=True))
        need(2*(defect+variation)<SCALE**2,'not a contraction')
    return unpack([Interval(z-RADIUS,z+RADIUS) for z in x],active)
