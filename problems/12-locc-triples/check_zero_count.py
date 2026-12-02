"""No successful residual parameter, and a successful forced-node split."""
from pathlib import Path
import sys

from check_empty_slice import Q, Real, frame_chart, householder, matmul
from check_polar_values import ONE, ZERO, census, diagonal, exterior_rotation

sys.path.insert(0, str(Path(__file__).resolve().parent/'feedback-chart'/'pencil'))
from check_endpoint import (Interval, bivector_spin, hodge_basis, interval,
                            lift_map, product, pull, sqrt_enclosure, trace)
from check_pair_nodes import squared_score


def check_nodes_are_ordinary(rotations):
    from check_pencil_quadric import determinant
    unit = diagonal((ONE,)*6)
    def combine(a,b,k):
        return [[x+k*y for x,y in zip(row,col)] for row,col in zip(a,b)]
    def tr(a):
        return sum((a[i][i] for i in range(6)),ZERO)
    two = Real(Q(2))
    for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
        left = tuple(zip(*rotations[i]))
        a, other = matmul(left,rotations[j]),matmul(left,rotations[k])
        c = tr(a)/two
        assert c != ONE and c != -ONE
        quadratic = combine(combine(matmul(a,a),a,-two*c),unit,ONE)
        for sign in (-ONE,ONE):
            numerator = matmul(combine(unit,a,sign),quadratic)
            divisor = Real(Q(4))*(ONE-sign*c)
            projection = [[x/divisor for x in row] for row in numerator]
            compressed = matmul(projection,other)
            assert two*tr(matmul(compressed,compressed)) != tr(compressed)*tr(compressed)
    for s in (-ONE,ONE):
        for t in (-ONE,ONE):
            a = combine(rotations[1],unit,s)
            b = combine(rotations[2],unit,t)
            assert determinant(combine(matmul(tuple(zip(*a)),a),
                                       matmul(tuple(zip(*b)),b),ONE)) != ZERO


def check_regular_fibers(rotations, q):
    from check_empty_slice import sturm_signs, variations
    from check_polar_values import interpolate, pencil_value
    from check_endpoint import solve
    for t,expected in ((-3,2),(Q(-11,10),4),(0,2)):
        poly = interpolate([pencil_value(rotations,(r,r+t,1)) for r in range(5)])
        negative,positive = sturm_signs(poly)
        assert len(poly)==5 and variations(negative)-variations(positive)==expected
    radical = sqrt_enclosure(interval(1-q*q))
    matrices = [[[interval(x.a)+x.b*radical for x in row] for row in m] for m in rotations]
    def sign_at(r):
        value = ZERO
        for c in reversed(poly):
            value=value*Real(r)+c
        return value.sign()
    for lo,hi,works in ((Q("-2.94462307"),Q("-2.94462305"),False),
                        (Q("-0.50794344"),Q("-0.50794342"),True)):
        assert sign_at(lo)*sign_at(hi)<0
        r = Interval(lo,hi)
        m = [[r*(matrices[0][j][i]+matrices[1][j][i])+matrices[2][j][i]
              for j in range(6)] for i in range(6)]
        axis = solve([row[:5] for row in m[:5]],[-row[5] for row in m[:5]])+(interval(1),)
        score = squared_score(matrices,axis,0,1)
        print("Regular fiber score:",float(score.lo),float(score.hi))
        assert score.hi<1 if works else score.lo>1


def verify(frame_vectors, q, expected_count, axis_index, axis_sign, bracket, upper_bound):
    frame = matmul(*(householder(v) for v in frame_vectors))
    data = frame_chart(frame, q, 1)
    rotations = [diagonal((ONE,)*6)] + [exterior_rotation(*s) for s in data]
    check_nodes_are_ordinary(rotations)
    assert census(rotations, expected_count) == [(False,False)]*expected_count
    if expected_count == 2:
        check_regular_fibers(rotations,q)
    for k in (axis_index,axis_index+1):
        for j in range(6):
            assert rotations[1][k][j] == (axis_sign if k == j else ZERO)
    radical = sqrt_enclosure(interval(1-q*q))
    def bound(x):
        return interval(x.a)+x.b*radical
    rotations = [[[bound(x) for x in row] for row in m] for m in rotations]
    gate = [[(bound(z.re),bound(z.im)) for z in row] for row in data[0][0]]
    lift = lift_map(hodge_basis())
    def axis(t):
        values = [interval(0)]*6
        values[axis_index:axis_index+2] = [t,interval(1)]
        return tuple(values)
    def missing(t):
        w = axis(t)
        bivector = bivector_spin(w,pull(rotations[2],w),lift)
        return trace(product(bivector,gate))[0]
    lower, upper = bracket
    left,right = missing(interval(lower)),missing(interval(upper))
    assert (left*right).hi < 0
    def eigenvector_residual(t):
        v = pull(rotations[2],axis(t))
        return t*v[axis_index+1]-v[axis_index]
    assert (eigenvector_residual(interval(lower))*eigenvector_residual(interval(upper))).hi < 0
    score = squared_score(rotations,axis(Interval(lower,upper)),0,2)
    print("Forced-node squared score enclosure:",float(score.lo),float(score.hi))
    assert score.hi < upper_bound


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    verify(((-3,1,-1,-2),(4,4,-4,3)), Q(51164507,107033232), 2, 2, ONE,
           (Q(1181,10000),Q(1183,10000)), Q(99,100))
    verify(((-2,2,-1,-2),(0,4,-3,1)), Q(-133,320), 0, 4, -ONE,
           (Q(1928,10000),Q(1930,10000)), Q(3,5))
