"""Exact generic rank and nondegeneracy specialization in the strict chart."""
from itertools import combinations, combinations_with_replacement, product
from check_pencil_reduction import (PRIME, ONE, ZERO, add, neg, multiply, inverse, identity,
                                    transpose, matrix_add, matrix_product, chart_matrices)

UPPER = tuple(combinations_with_replacement(range(4),2))
EDGES = tuple(combinations(range(4),2))


def sub(x,y):
    return add(x,neg(y))


def reduce(rows, columns):
    a=[list(row) for row in rows]
    pivots=[]
    for j in range(columns):
        k=len(pivots)
        i=next((i for i in range(k,len(a)) if a[i][j]!=ZERO),None)
        if i is None:continue
        a[i],a[k]=a[k],a[i]
        reciprocal=inverse(a[k][j])
        a[k]=[multiply(v,reciprocal) for v in a[k]]
        for i,row in enumerate(a):
            if i!=k and row[j]!=ZERO:
                a[i]=[sub(x,multiply(row[j],y)) for x,y in zip(row,a[k])]
        pivots.append(j)
    return a,pivots


def kernel(rows):
    n=len(rows[0])
    reduced,pivots=reduce(rows,n)
    basis=[]
    for j in range(n):
        if j in pivots:continue
        v=[ONE if k==j else ZERO for k in range(n)]
        for row,i in zip(reduced,pivots):v[i]=neg(row[j])
        basis.append(v)
    return basis


def inv(m):
    n=len(m)
    a,pivots=reduce([row+col for row,col in zip(m,identity(n))],n)
    assert len(pivots)==n
    return [row[n:] for row in a]


def symmetrizers(m):
    system=[]
    for i,j in UPPER:
        s=[[ONE if (a,b) in ((i,j),(j,i)) else ZERO for b in range(4)] for a in range(4)]
        sm=matrix_product(s,m)
        col=matrix_add(sm,transpose(sm))
        system.append([col[a][b] for a,b in UPPER])
    basis=kernel(transpose(system))
    assert len(basis)==2
    return [[[v[UPPER.index((min(i,j),max(i,j)))] for j in range(4)]
             for i in range(4)] for v in basis]


def hyperdet(v):
    a,b,c,d,e,f,g,h=v
    u=sub(multiply(a,d),multiply(b,c))
    w=sub(multiply(e,h),multiply(f,g))
    middle=sub(add(multiply(a,h),multiply(d,e)),add(multiply(b,g),multiply(c,f)))
    return sub(multiply(middle,middle),multiply((4,0),multiply(u,w)))


def check(gates):
    _,w,v=gates
    h=matrix_product(inv(w),v)
    factors=(symmetrizers(transpose(w)),symmetrizers(v),symmetrizers(h))
    cols=[]
    for k,s,t in product(*factors):
        a=matrix_product(matrix_product(s,k),t)
        cols.append([sub(a[i][j],a[j][i]) for i,j in EDGES])
    line=kernel(transpose(cols))
    assert len(line)==2
    for n in range(5):
        vec=[add(a,multiply((n,0),b)) for a,b in zip(*line)]
        val=hyperdet(vec)
        if val!=ZERO:return val
    raise AssertionError("hyperdeterminant vanishes on the line")


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    for sheet,matrices,_,_ in chart_matrices():
        for direction,gates in [('forward',matrices),('reverse',[transpose(m) for m in matrices])]:
            residue=check(gates)
            print(f"Sheet {sheet:+}, {direction}: rank six, nonzero hyperdeterminant {residue} mod {PRIME}.")
