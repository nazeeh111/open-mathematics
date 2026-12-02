"""Check the one-way status of both zero-residual-count examples."""
import gzip
import json
from fractions import Fraction as Q
from math import isqrt, lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[1])]
from check_empty_slice import householder, matmul, frame_chart, adjoint, Complex, Real, rc
from check_one_way import check_cover, observables, SCALE


def matrices(first, second, q):
    frame = matmul(householder(first), householder(second))
    data = frame_chart(frame, q, 1)
    scale = 10**20
    rad = 1-q*q
    lower = Q(isqrt(rad.numerator*scale**2//rad.denominator), scale)
    def approx(x):
        assert not x.b or x.radical == rad
        y = Q(round((x.a+x.b*lower)*scale),scale)
        assert abs(y-x.a-x.b*lower)+abs(x.b)/scale < Q(1,10**15)
        return y
    gates = [tuple(tuple(tuple(approx(x) for x in (z.re,z.im)) for z in row)
                        for row in g) for g,_ in data]
    # Exact transpose symmetry gives the same ray equations for both senders.
    assert all(tuple(zip(*g)) == g for g,_ in data)
    return gates


def phase_numerator(index, width, negative):
    t = 2*index+1-width
    sign = -1 if negative else 1
    return sign*(width**2-t**2), sign*2*t*width, width**2+t**2


def positive_definite(matrix):
    # Fraction-free elimination: the diagonal pivots are leading minors.
    previous = 1
    for k in range(4):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1,4):
            for j in range(k+1,4):
                matrix[i][j] = (matrix[i][j]*pivot-matrix[i][k]*matrix[k][j])//previous
        previous = pivot
    return True


def check_leaf(hs, scale, record):
    patch,depth,i,j,lam = record
    width = 2**depth
    a,b,l = phase_numerator(i,width,patch & 1)
    c,d,m = phase_numerator(j,width,patch & 2)
    denominator = 4*l*m*scale
    rows = []
    for h in hs:
        h01,k01 = h[0][1]
        h23,k23 = h[2][3]
        upper = ((h[0][0][0]+h[1][1][0])*l+2*(h01*a-k01*b))*m
        lower = ((h[2][2][0]+h[3][3][0])*m+2*(h23*c-k23*d))*l
        real = imag = 0
        for (x,y),u,v in ((h[0][2],l*m,0),(h[0][3],l*c,l*d),
                          (h[1][2],a*m,-b*m),(h[1][3],a*c+b*d,a*d-b*c)):
            real += x*u-y*v
            imag += x*v+y*u
        rows.append((upper+lower,2*real,-2*imag,upper-lower))
    gram = [[sum(row[i]*row[j] for row in rows) for j in range(4)] for i in range(4)]
    # Clear all denominators in G + diag(lambda-beta²,-lambda,-lambda,-lambda).
    beta_den = 10**10*width
    beta_num = 4*10**10+10001*width
    multiplier = beta_den**2*SCALE
    gram = [[x*multiplier for x in row] for row in gram]
    shift = lam*denominator**2*beta_den**2
    gram[0][0] += shift - (beta_num*denominator)**2*SCALE
    for j in range(1,4):
        gram[j][j] -= shift
    assert positive_definite(gram), record


def exclude_one_way():
    gates = matrices((-3,1,-1,-2),(4,4,-4,3),Q(51164507,107033232))
    assert abs(gates[0][2][2][1]) - Q(1,10**15) > Q(1,2)
    assert (Q(1,10**6)-Q(1,10**15))**2 > 80*Q(1,10**15)
    hs = observables((None,*gates))
    with gzip.open(HERE/'zero_cover.json.gz','rt') as stream:
        rows = json.load(stream)['forward']
    check_cover(rows)
    scale = lcm(*(x.denominator for h in hs for row in h for z in row for x in z))
    hs = [[[[int(x*scale) for x in z] for z in row] for row in h] for h in hs]
    for record in rows:
        check_leaf(hs,scale,record)
    print(f"{len(rows)} exact leaves exclude a hollow ray for either sender.",flush=True)


def certify_one_way():
    from check_endpoint import interval, sqrt_enclosure, solve_rational
    q = Q(-133,320)
    frame = matmul(householder((-2,2,-1,-2)),householder((0,4,-3,1)))
    (w,_),(v,_) = frame_chart(frame,q,1)
    assert w == tuple(zip(*w)) and v == tuple(zip(*v))
    relatives = [w,matmul(adjoint(w),v),v]
    center = list(map(Q,("0.329330880792","-0.476384559408","0.395533865422",
                         "-0.944214578873","-0.122134776481","0.292253508743")))
    x = [rc(1)]+[Complex(Real(center[j]),Real(center[j+3])) for j in range(3)]
    def form(left,m,right):
        return sum((a.adjoint()*z*b for a,row in zip(left,m)
                    for z,b in zip(row,right)), Complex())
    radical = sqrt_enclosure(interval(1-q*q))
    def enclose(z):
        return interval(z.a) + z.b*radical
    def components(zs):
        return [enclose(z.re) for z in zs] + [enclose(z.im) for z in zs]
    f = components([form(x,m,x) for m in relatives])
    columns = []
    for j in range(6):
        dx = [rc(0)]*4
        dx[1+j%3] = rc(1) if j<3 else Complex(Real(),Real(Q(1)))
        columns.append(components([form(dx,m,x)+form(x,m,dx) for m in relatives]))
    jac = list(zip(*columns))
    mid = [[(z.lo+z.hi)/2 for z in row] for row in jac]
    radius = Q(1,10**8)
    identity = [[Q(i==j) for j in range(6)] for i in range(6)]
    for i in range(6):
        row = solve_rational(list(zip(*mid)),identity[i])
        shift = sum(a*b for a,b in zip(row,f)).bound()
        slope = sum((sum(a*b for a,b in zip(row,column))-identity[i][j]).bound()
                    for j,column in enumerate(columns))
        # Each Hessian entry has magnitude <=2 for every unitary relative.
        slope += 72*radius*sum(abs(a) for a in row)
        assert slope < 1 and shift + slope*radius < radius
    print("A contraction certifies a common hollow ray on the second input.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("certificate verification requires assertions")
    certify_one_way()
    exclude_one_way()
