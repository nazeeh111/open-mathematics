"""No successful residual parameter, and a successful forced-node split."""
from pathlib import Path
import sys

from check_empty_slice import Q, frame_chart, householder, matmul
from check_polar_values import ONE, ZERO, census, diagonal, exterior_rotation

sys.path.insert(0, str(Path(__file__).resolve().parent/'feedback-chart'/'pencil'))
from check_endpoint import (Interval, bivector_spin, hodge_basis, interval,
                            lift_map, product, pull, sqrt_enclosure, trace)
from check_pair_nodes import squared_score


def verify(frame_vectors, q, expected_count, axis_index, axis_sign, bracket, upper_bound):
    frame = matmul(*(householder(v) for v in frame_vectors))
    data = frame_chart(frame, q, 1)
    rotations = [diagonal((ONE,)*6)] + [exterior_rotation(*s) for s in data]
    assert census(rotations, expected_count) == [(False,False)]*expected_count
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
