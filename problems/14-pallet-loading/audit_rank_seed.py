"""Exact replay of the rank-three placement example.  Python 3.10+, stdlib."""
from itertools import product
from fractions import Fraction as F
from math import gcd

A = (
    (1,0,0,0,0,0),
    (0,1,1,0,0,0),
    (0,0,1,1,0,0),
    (0,0,0,1,1,0),
    (0,0,0,0,1,2),
)
B = (
    (1,1,0,0,0,0),
    (0,1,1,1,0,0),
    (0,0,1,1,1,1),
    (0,0,0,1,1,2),
)
P = (
    (42,1,24,11),
    (41,1,22,10),
    (18,1,14,1),
    (30,1,19,6),
    (19,2,11,5),
)
M = (
    (10,4,2,8,2,2),
    (4,4,4,0,4,2),
    (2,4,0,2,0,2),
    (8,0,2,6,2,0),
    (2,4,0,2,0,2),
    (2,2,2,0,2,1),
)
J = range(6)
marks = (2,4,5,7,8,9,10,11,12,14,15,17)
starts = (0,3,5,6,8)
base = (0,3,5,6,8,9,10,11,12,14,15,17,20)
selector = (0,0,0,1,1,2,3,3,4)


def dot(r,s):
    return sum(x*y for x,y in zip(r,s,strict=True))


def mult(U,V):
    return tuple(tuple(dot(r,c) for c in zip(*V,strict=True)) for r in U)


def tr(U):
    return tuple(zip(*U,strict=True))


def rank(T):
    U = [list(map(F,r)) for r in T]
    n = 0
    for i in range(len(U[0])):
        q = next((j for j in range(n,len(U)) if U[j][i]),None)
        if q is None:
            continue
        U[q],U[n] = U[n],U[q]
        for j in range(n+1,len(U)):
            f = U[j][i]/U[n][i]
            U[j] = [a-f*b for a,b in zip(U[j],U[n],strict=True)]
        n += 1
    return n


def matrices():
    assert sum(map(sum,P)) == 279 and min(map(min,P)) > 0
    assert sum(map(sum,M)) == 93 and min(map(min,M)) == 0
    assert M == tr(M)
    assert set(sum(mult(mult(A,M),tr(B)),())) == {14}
    Q = mult(mult(tr(A),P),B)
    assert max(Q[i][j]+Q[j][i] for i,j in product(J,J)) == 84
    support = [(i,j) for i,j in product(J,J) if M[i][j]]
    assert all((Q[i][j]+Q[j][i] == 84) == (M[i][j]>0)
               for i,j in product(J,J))
    # Direct verification of uniqueness for the two orientations, w/o transpose averaging.
    rows = [[s[i]*t[j] for i,j in support] for C,D in ((A,B),(B,A))
            for s,t in product(C,D)]
    assert rank(rows) == len(support) == 28
    assert rank(M) == 3
    L = ((0,1,1),(1,0,0),(0,1,0),(0,0,1),(0,1,0),(F(1,2),0,0))
    assert mult(L,M[1:4]) == M
    U = (0,2,-2,2,-2,1)
    V = (1,-1,1,0,-2,1)
    W = (1,-1,0,1,-1,0)
    assert rank(A)==5 and rank(B)==4 and rank((U,V,W))==3
    assert not any(dot(r,U) for r in A)
    assert not any(dot(r,z) for r,z in product(B,(V,W)))
    Z = tuple(-2*v+6*w for v,w in zip(V,W))
    assert all(Z[i]==U[i] for i in (2,4)) and U[1]*U[3]-Z[1]*Z[3]==28
    return support


def family(u):
    if type(u) is not int or u<2:
        raise ValueError
    a,b = 3*u+1,5*u+1
    W = 5*a+b
    assert gcd(a,b) == (1 if u%2==0 else 2)
    assert 6*a <= W and 4*b <= W
    for i,j in product(range(8),range(6)):
        assert (3*i+5*j<=20)==(i*a+j*b<=W)
    return W,a,b


def witness():
    out=[]
    for i,j in product(range(5),range(4)):
        for x,y,w,h in ((starts[i],starts[j],3,5),(starts[j],starts[i],5,3)):
            for X,Y in product((x,20-x-w),(y,20-y-h)):
                out.append((X,Y,w,h,P[i][j]))
    return out


def transfer(W,a,b):
    """Move the 160 placements and 4*28 prices in the proof to the new square."""
    pairs = [(3*i+5*j,i*a+j*b) for i in range(7) for j in range(5)
             if 3*i+5*j<=20]
    assert max(q for _,q in pairs)==W
    def move(x):
        return max(q for p,q in pairs if p<=x)
    def atom(x):
        return min(q for p,q in pairs if p>x)-1
    rectangles = [(move(x),move(y),a if w==3 else b,a if h==3 else b,n)
                  for x,y,w,h,n in witness()]
    prices = [(atom(x),atom(y),M[min(i,11-i)][min(j,11-j)])
              for i,x in enumerate(marks) for j,y in enumerate(marks)
              if M[min(i,11-i)][min(j,11-j)]]
    assert len(rectangles)==160 and len(prices)==112
    return rectangles,prices


def intervals():
    for w,C in ((3,A),(5,B)):
        for z in range((20-w)//2+1):
            row = tuple(sum(z<=x<z+w for x in (m,19-m)) for m in marks[:6])
            assert all(y>=x for x,y in zip(C[selector[z]],row,strict=True))
        for i,row in enumerate(C):
            z = starts[i]
            assert z in base and z+w in base
            for j in J:
                E = (base[j],base[11-j])
                assert row[j]==sum(z<=x<z+w for x in E)


def audit(W,a,b,literal=False):
    rect,prices=transfer(W,a,b)
    assert all(0<=x<=W-w and 0<=y<=W-h and (w,h) in {(a,b),(b,a)}
               and p>0 for x,y,w,h,p in rect)
    assert all(0<=x<W and 0<=y<W and p>0 for x,y,p in prices)
    X = {0,W}
    Y = {0,W}
    for x,y,w,h,p in rect:
        X.update((x,x+w))
        Y.update((y,y+h))
    for i,j in product(X,Y):
        assert sum(p for x,y,w,h,p in rect if x<=i<x+w and y<=j<y+h)<=84
    assert F(sum(r[-1] for r in rect),84)==F(186,7)
    assert F(sum(r[-1] for r in prices),14)==F(186,7)
    def positions(T,w):
        if literal:
            return range(W-w+1)
        return {0}|{v+1 for v in T if v+1<=W-w}
    checks=0
    for w,h in ((a,b),(b,a)):
        for i,j in product(positions([x for x,y,p in prices],w),
                           positions([y for x,y,p in prices],h)):
            assert sum(p for x,y,p in prices if i<=x<i+w and j<=y<j+h)>=14
            checks+=1
    # Matrix rank of the displayed pricing.
    xs = sorted({x for x,y,p in prices})
    ys = sorted({y for x,y,p in prices})
    assert rank([[sum(p for x,y,p in prices if (i,j)==(x,y))
                  for i in xs] for j in ys])==3
    return checks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    matrices()
    intervals()
    print('Dual and primal identities verified. Rank 3. Active columns 28, full rank.')
    boards=[(20,3,5)]+[family(t) for t in (2,3,4,5,10,30,101,2**127,2**511,2**4096)]
    literal=sum(audit(*z,True) for z in boards[:6])
    short=sum(audit(*z) for z in boards)
    print('Exact value 186/7. Ordinary optimum 26. Tested',len(boards),'boards.')
    print('Full placement inequalities',literal,'and critical windows',short)
    print('Largest side bits',boards[-1][0].bit_length())
