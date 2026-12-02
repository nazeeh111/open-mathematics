"""Certified complete one-way ray counts by a degree-twenty Segre section."""
from fractions import Fraction as Q
from itertools import combinations
import json

from check_pair_nodes import HERE, add, adjoint, chart_gates, conjugate, interval, mul, product
from check_endpoint import hull_round, sqrt_enclosure
import sys
sys.path.insert(0,str(HERE.parents[1]))
from check_zero_count import frame_chart, householder, matmul

RADIUS = Q(1,10**9)
ZERO = (Q(0),Q(0))
ONE = (Q(1),Q(0))


def exact_case(a,b,q):
    data = frame_chart(matmul(householder(a),householder(b)),q,1)
    rad = sqrt_enclosure(interval(1-q*q))
    def bound(v):
        return hull_round(interval(v.a)+v.b*rad)
    identity = [[(interval(i==j),interval(0)) for j in range(4)] for i in range(4)]
    return [identity]+[[[(bound(z.re),bound(z.im)) for z in row] for row in m] for m,_ in data]


def csum(values):
    x,y = ZERO
    for a,b in values:
        x,y = x+a,y+b
    return x,y


def inverse_center(matrix):
    # Floating point only proposes a preconditioner. Its invertibility and
    # adequacy follow from the rational interval contraction below.
    n = len(matrix)
    def mid(z):
        return complex(*(float((v.lo+v.hi)/2) for v in z))
    a = [[mid(z) for z in row]+[complex(i==j) for j in range(n)]
         for i,row in enumerate(matrix)]
    for j in range(n):
        k = max(range(j,n),key=lambda i: abs(a[i][j]))
        a[j],a[k] = a[k],a[j]
        a[j] = [z/a[j][j] for z in a[j]]
        for i in range(n):
            if i!=j:
                a[i] = [x-a[i][j]*y for x,y in zip(a[i],a[j])]
    return [[(Q(round(z.real*10**12),10**12),Q(round(z.imag*10**12),10**12))
             for z in row[n:]] for row in a]


def ray(data,radius=RADIUS):
    pivot, free = data
    assert pivot in range(4) and len(free)==3
    center = [tuple(map(Q,z)) for z in free]
    center.insert(pivot,ONE)
    box = [(interval(a,0 if i==pivot else radius),interval(b,0 if i==pivot else radius))
           for i,(a,b) in enumerate(center)]
    return center,box,[i for i in range(4) if i!=pivot]


def certify(relatives, record,radius=RADIUS):
    x,xb,ix = ray(record[0],radius)
    y,yb,iy = ray(record[1],radius)
    f,jac = [],[]
    for m in relatives:
        mx = [csum(mul(a,b) for a,b in zip(row,x)) for row in m]
        ym = [csum(mul(a,b) for a,b in zip(y,col)) for col in zip(*m)]
        f.append(csum(mul(a,b) for a,b in zip(y,mx)))
        jac.append([ym[j] for j in ix]+[mx[j] for j in iy])
    approx = inverse_center(jac)
    for i,row in enumerate(approx):
        u,v = csum(mul(a,b) for a,b in zip(row,f))
        shift = max(u.bound(),v.bound())
        slope = Q(0)
        for j,col in enumerate(zip(*jac)):
            u,v = csum(mul(a,b) for a,b in zip(row,col))
            slope += (u-int(i==j)).bound()+v.bound()
        slope += 72*radius*sum(abs(a)+abs(b) for a,b in row)
        assert slope < 1 and shift + slope*radius < radius
    return xb,yb


def separate(a,b):
    for i,j in combinations(range(4),2):
        x,y = mul(a[i],b[j])
        z,w = mul(a[j],b[i])
        if x.hi<z.lo or z.hi<x.lo or y.hi<w.lo or w.hi<y.lo:
            return True
    return False


def discriminator(boxes):
    from check_endpoint import inverse
    def dot(x,y):
        return csum(mul(a,b) for a,b in zip(x,y))
    finite = []
    for x,y in boxes:
        a,b=dot(x,y)
        if a.lo>0 or a.hi<0 or b.lo>0 or b.hi<0:
            recip=inverse(a*a+b*b)
            finite.append((x,y,(a*recip,-b*recip)))
    assert len(finite)==8
    total=(interval(0),interval(0))
    for x,y,i in finite:
        for u,v,j in finite:
            trace=mul(mul(i,j),mul(dot(y,u),dot(v,x)))
            total=add(total,mul(trace,trace))
    return interval(16)-total[0]


def verify_off_diagonals(physical,relatives):
    # Both physical bases are complete. Every pair in the same basis
    # is among the pairs whose inner product enclosure contains zero.
    def inner(x,y):
        return csum(mul(conjugate(a),b) for a,b in zip(x,y))
    def includes_zero(z):
        return all(v.lo<=0<=v.hi for v in z)
    pairs=0
    for x,y in combinations(physical,2):
        if not includes_zero(inner(x,y)):
            continue
        pairs+=1
        for m in relatives:
            my=[csum(mul(a,b) for a,b in zip(row,y)) for row in m]
            assert not includes_zero(inner(x,my))
    assert pairs==12
    print("All three relative matrices have nonzero off-diagonal entries in both hollow bases.")


def check(gates,records,count, verify_entries=False):
    rel = [product(adjoint(gates[i]),gates[j]) for i in range(3) for j in range(3) if i!=j]
    rel = [[[(hull_round(a),hull_round(b)) for a,b in row] for row in m] for m in rel]
    boxes = [certify(rel,r) for r in records]
    assert len(boxes)==20
    for (x,y),(u,v) in combinations(boxes,2):
        assert separate(x,u) or separate(y,v)
    physical = []
    for i,(x,y) in enumerate(boxes):
        u,v = list(map(conjugate,y)),list(map(conjugate,x))
        possible = [j for j,(a,b) in enumerate(boxes) if not separate(a,u) and not separate(b,v)]
        assert len(possible)==1
        if possible[0]==i:
            physical.append(x)
    if count==0:
        from check_endpoint import inverse
        cap=interval(0)
        def norm2(v):
            return sum(a*a+b*b for a,b in v)
        for x,y in boxes:
            a,b=csum(mul(v,w) for v,w in zip(x,y))
            if a.lo>0 or a.hi<0 or b.lo>0 or b.hi<0:
                weight=a*a+b*b
                cap+=Q(1,4)*weight*inverse(weight+norm2(x)*norm2(y))
        assert cap.hi<Q(94,100)
        print("Restricted product-detector acceptance below 0.94.")
    delta=discriminator(boxes)
    assert delta.hi<0 if count==0 else delta.lo>0
    print(f"Discriminator enclosure: {float(delta.lo):.6f} to {float(delta.hi):.6f}.")
    fixed=len(physical)
    assert fixed==count
    if verify_entries:
        verify_off_diagonals(physical,rel)
    print(f"20 distinct transverse points; {fixed} physical hollow rays.",flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    records=json.loads((HERE/'hollow_section_centers.json').read_text())
    check(exact_case((-3,1,-1,-2),(4,4,-4,3),Q(51164507,107033232)), records['first'],0)
    check(exact_case((-2,2,-1,-2),(0,4,-3,1),Q(-133,320)),records['second'],8)
    gates=chart_gates(json.loads((HERE/'pair_nodes_fixture.json').read_text()))
    check(gates,records['elliptic'],8,True)
    check([tuple(zip(*m)) for m in gates],records['elliptic-reverse'],8,True)
