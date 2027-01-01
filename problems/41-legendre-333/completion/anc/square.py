"""Alternative integer test for two different partners.

At every nonprincipal character form the squared real part of the
midpoint of the second pair. Require this to be a square in two
finite fields and nonnegative on summing with test weights.
"""
from math import isqrt
if not __debug__:raise RuntimeError("Enable assertions.")

def product_37(x,y):
    return [sum(a*b for a,b in zip(x,y[j::-1]+y[:j:-1]))for j in range(37)]

def linear(*terms):
    return [sum(c*f[i]for c,f in terms) for i in range(37)]

def delta(j):
    return [int(k==j%37)for k in range(37)]

def sym(j):
    return linear((1,delta(j)),(1,delta(-j)))

def frame(j,e):
    # Keep the largest free index for the equation on the sum.
    cols=[i for i in reversed(range(2,19)) if i!=j]
    fixed=linear((-9,sym(1)),(-9,sym(j) if j else delta(0)))
    last=sym(cols.pop())if not j else delta(0)
    size=sum(last)
    assert (e-18-sum(fixed))%size==0 and len(cols)==16
    c=(e-18-sum(fixed))//size
    return [linear((1,fixed),(c,last))]+[linear((1,sym(v)),(-2//size,last))for v in cols]

def invert(a):
    v=delta(0)
    for i in range(2,19):
        v=product_37(v,[a[j*i%37] for j in range(37)])
    d=product_37(a,v)
    q=d[0]-d[1]
    assert q>0 and d[1:]==[d[1]]*36
    return v,q

def trace(r):return 37*r[0]-sum(r)
def data(j,s,e):
    # At z, let u=2-z^(2s)-z^(-2s) and D=z+1/z-z^j-z^(-j).
    # 4u times the square is -A H^2 - B H + C.
    u=linear((2,delta(0)),(-1,sym(2*s)))
    v=linear((1,sym(1)),(-1,sym(j)))
    A=linear((4,u),(1,product_37(v,v)))
    B=linear((36,product_37(u,linear((1,sym(1)),(1,sym(j))))))
    C=product_37(u,linear((1376,delta(0)),(-324,u)))
    Q=linear((1,product_37(B,B)),(4,product_37(A,C)))
    # Compare (2AH+B)^2 <= Q by adding the normalized inequalities
    # in the real embeddings. Here Q is positive from its factored formula.
    w,q=invert(Q)
    V=frame(j,e)
    L=[linear((2,product_37(A,h)),(int(k==0),B))for k,h in enumerate(V)]
    assert all(r[1:]==r[:0:-1]for r in L)
    lhs=[product_37(w,x) for x in L]
    M=[[trace(product_37(x,y))for x in L]for y in lhs]
    # Fraction-free completion of squares. All pivots are positive.
    def squares():
        old=1
        for k in range(16,0,-1):
            a=M.pop()
            diag=a[k]
            assert diag>0
            T=2**17
            norm=q*diag*old
            row=[(-1 if x<0 else 1)*isqrt((T*x)**2//norm)for x in a]
            assert 9*sum(map(abs,row))<2**30
            yield row
            for i,line in enumerate(M):
                t=line.pop()
                for l,x in enumerate(line):
                    line[l],r=divmod(x*diag-t*a[l],old)
                    assert not r
            old=diag
        v=M[0][0]
        assert v>=0
        yield [isqrt(v*(2**34)//(q*old))]
    cuts=list(squares())[::-1]
    return ''.join(' '.join(map(str,a))+'\n'for a in [[j,s,e],*V,*cuts])

def records():
    for s in range(18,0,-1):
        for j in [*range(2,19),0]:
            for e in ([1,-1]if j else [1]):
                yield j,s,e

if __name__=='__main__':
    for key in records():print(data(*key),end='')
