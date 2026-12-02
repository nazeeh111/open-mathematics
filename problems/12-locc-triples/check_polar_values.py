"""Exact discriminant of the polar projection on the empty-slice fixture."""
from math import factorial
from check_pencil_quadric import Q, Real, ZERO, ONE, diagonal, exterior_rotation, special_chart, pencil_value
from check_empty_slice import negative_remainder


def interpolate(values):
    """Newton forward differences at consecutive nonnegative integers."""
    result = [ZERO] * len(values)
    basis = [ONE]
    for k in range(len(result)):
        factor = values[0] / Real(Q(factorial(k)))
        for j, value in enumerate(basis):
            result[j] = result[j] + factor * value
        values = [right - left for left, right in zip(values, values[1:])]
        basis = [x - Real(Q(k))*y for x, y in zip([ZERO]+basis, basis+[ZERO])]
    while result and result[-1] == ZERO:
        result.pop()
    return result


def discriminant(rotations, t):
    values = [pencil_value(rotations, (r, r+t, 1)) for r in range(5)]
    e, d, c, b, a = (interpolate(values) + [ZERO]*5)[:5]
    i = Real(Q(12))*a*e - Real(Q(3))*b*d + c*c
    j = (Real(Q(72))*a*c*e + Real(Q(9))*b*c*d - Real(Q(27))*(a*d*d+b*b*e)
         - Real(Q(2))*c*c*c)
    return (Real(Q(4))*i*i*i-j*j)/Real(Q(27))


def divide_linear(poly, root):
    quotient = [ZERO] * (len(poly)-1)
    carry = poly[-1]
    for k in reversed(range(len(quotient))):
        quotient[k] = carry
        carry = poly[k] + root*carry
    assert carry == ZERO
    return quotient


def classify(rotations, brackets):
    results = []
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent/'feedback-chart'/'pencil'))
    from check_endpoint import Interval, interval, inverse, solve, sqrt_enclosure
    from check_pair_nodes import squared_score
    radicand = next(x.radical for m in rotations for row in m for x in row if x.b)
    radical=sqrt_enclosure(interval(radicand))
    def enclose(x):
        return interval(x.a)+x.b*radical
    samples = []
    for t in (-1,1):
        # These special fibers contain just the two affine forced nodes.
        factor = pencil_value(rotations,(2,2+t,1))/Real(Q(4*(2+t)**2))
        assert factor != ZERO
        for r in range(5):
            assert pencil_value(rotations,(r,r+t,1)) == factor*Real(Q(r*r*(r+t)**2))
    for t in range(7):
        coeff = interpolate([pencil_value(rotations,(r,r+t,1)) for r in range(5)])
        samples.append((coeff+[ZERO]*5)[:5])
    rows = [[enclose(c) for c in interpolate(list(column))] for column in zip(*samples)]
    matrices = [[[enclose(x) for x in row] for row in m] for m in rotations]
    for left,right in brackets:
        t=Interval(left,right)
        coefficients=[]
        for row in rows:
            value=interval(0)
            for x in reversed(row):
                value=value*t+x
            coefficients.append(value)
        e,d,c,b,a=coefficients
        inverse(a)
        A,B,C=8*a*c-3*b*b,12*a*d-2*b*c,16*a*e-b*d
        inverse(A)
        L=4*a*(B*B-A*C)-3*b*A*B+2*c*A*A
        K=4*a*B*C-3*b*A*C+d*A*A
        r=-K*inverse(L)
        verdicts=[]
        for rotations_side in (matrices,[list(zip(*m)) for m in matrices]):
            m=[[r*rotations_side[0][j][i]+(r+t)*rotations_side[1][j][i]+rotations_side[2][j][i]
                for j in range(6)] for i in range(6)]
            v=solve([row[:5] for row in m[:5]],[-row[5] for row in m[:5]])+(interval(1),)
            score=squared_score(rotations_side,v,0,1)
            assert score.hi<1 or score.lo>1
            verdicts.append(score.hi<1)
        results.append(tuple(verdicts))
        print(f"t near {float(left):.9f}: Alice/Bob success {tuple(verdicts)}")
    return results


def census(rotations, expected_count):
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    # Each coefficient of r^j has t-degree at most 6-j. The binary quartic
    # discriminant has degree six and weight twelve, hence t-degree at most 24.
    poly = interpolate([discriminant(rotations,t) for t in range(25)])
    for root in (-ONE, ONE):
        for _ in range(4):
            poly = divide_linear(poly,root)
    print("Residual degree:",len(poly)-1, flush=True)
    seq = [poly, [Real(Q(i))*x for i,x in enumerate(poly) if i]]
    while len(seq[-1]) > 1:
        row = negative_remainder(*seq[-2:])
        if not row:
            break
        scale = row[-1] if row[-1].sign()>0 else -row[-1]
        seq.append([x/scale for x in row])
    def variations(x):
        signs = []
        for row in seq:
            if x in ('-', '+'):
                sign = row[-1].sign()*((-1)**(len(row)-1) if x=='-' else 1)
            else:
                value = ZERO
                for coeff in reversed(row):
                    value = value*Real(Q(x)) + coeff
                sign = value.sign()
            if sign:
                signs.append(sign)
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    print("Sturm variations at -infinity, -1, +1, +infinity:",
          [variations(x) for x in ('-',-1,1,'+')])
    assert len(poly)==15 and len(seq[-1])==1
    assert variations('-')-variations('+')==expected_count
    def sign_at(x):
        value = ZERO
        for coeff in reversed(poly):
            value = value*Real(Q(x)) + coeff
        return value.sign()
    assert sign_at(-1) != 0 and sign_at(1) != 0
    # The r^4 coefficient has degree at most two in t. Coprimality
    # excludes all collisions at the projection center, even complex ones.
    leading_samples = []
    for t in range(3):
        row = interpolate([pencil_value(rotations,(r,r+t,1)) for r in range(5)])
        leading_samples.append((row + [ZERO]*5)[4])
    first, second = poly, interpolate(leading_samples)
    while second:
        rem = negative_remainder(first, second)
        first, second = second, [x/rem[-1] for x in rem] if rem else []
    assert len(first) == 1
    print("All fourteen complex residual values avoid the center and the three forced fibers.")
    brackets = []
    grid = [Q(i,16) for i in range(-512,513)]
    for left,right in zip(grid,grid[1:]):
        sign = sign_at(left)
        if sign*sign_at(right)<0:
            for _ in range(85):
                middle=(left+right)/2
                if sign_at(middle)==sign:
                    left=middle
                else:
                    right=middle
            brackets.append((left,right))
    assert len(brackets)==expected_count
    return classify(rotations,brackets)


if __name__ == '__main__':
    rotations = [diagonal((ONE,) * 6)] + [exterior_rotation(*s) for s in special_chart()]
    assert census(rotations, 6) == [(False, False)] + [(True, True)]*4 + [(False, False)]
