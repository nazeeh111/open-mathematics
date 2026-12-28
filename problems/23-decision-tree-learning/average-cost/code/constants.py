"""Exact checks for the explicit dimension in the amplification proof.

The DNF and the functions of this dimension are not materialized. The tests
below verify the finite parameter inequalities used with the analytic bounds.
"""
from fractions import Fraction as R
from math import isqrt
import json


def check():
    def tiny(k):
        return R(1, 1 << k)

    N = 2**384
    w = 2**96
    delta, beta, theta, rho = map(tiny,(16,19,20,19))
    a, d, b = R(67,16), R(33,8), R(133,32)
    C, K, m = R(320,133), 10, 6
    assert C*b == K and C >= 2 and a-b == R(1,32)
    assert b/d == R(133,132)
    assert 1-C/3 == R(79,399)
    # The exponent comparison is equivalent to this integer inequality.
    assert 133**36000 > (m*N)*132**36000
    root = 2**128
    assert root**3 == N and w**4 == N
    assert tiny(384) < beta-theta and tiny(384) < delta/4
    # On the grid, total minority >= delta*N/4 implies >=delta*N/4 interior bits.
    assert rho + delta/4*R(1,2) == delta/4
    mean = rho*(delta/4)*N
    assert mean/2==tiny(38)*N
    sample_min=w*tiny(38)
    assert sample_min//2==2**57 and rho*(2**57)==2**38
    assert R(1,4*root)+4/mean < tiny(129)
    # (1+x)^w lies in [1-w|x|,1+2w|x|] in the range used.
    assert 2*w*6/root < tiny(28)
    assert 6/root <= R(1,3)  # A typical word has at least N/3 ones.
    repeat=R(3*w*(w-1),2*N)
    assert repeat+4/sample_min < tiny(55)
    assert (1-tiny(28))*(1-tiny(55)) >= 1-tiny(27)
    # For the floor in the number of terms and for the upper estimate
    # use 2^(-w) <= 2^(-100), avoiding numbers with 2^96 bits.
    assert w >= 100
    assert tiny(27)+tiny(100)<tiny(26)
    assert (1+tiny(28))/(1-2*tiny(100)) < 1+tiny(26)
    assert 2*tiny(26)+tiny(129) < tiny(24)
    assert theta/2+tiny(24)+theta/4 < theta
    assert theta-2*tiny(24) > tiny(21)
    # The union bound over the grid has log size <= 769*N.
    # With exp(2^38) >= 2^(2^38), the finite gap in exponents suffices.
    assert 769*N < 2**394
    assert theta**2/128 == tiny(47)
    assert 2**38-47>396 and 2**396-2**394>21
    tau = 2*beta+1/R(root)
    sqrt_upper = tiny(188)
    assert (C*C+2*C*b)/N < sqrt_upper**2
    loss=(m*m+K*m)*tau+C*delta*m+m*sqrt_upper
    assert loss < R(1,1000) < a-b
    return dict(m=m, log2_N=384, log2_width=96, log2_interior_hits=57,
                delta=str(delta), beta=str(beta), theta=str(theta), penalty=str(C),
                outer=str(a), partition=str(d), preserved=str(b), error="1/3",
                coefficient=str(1-C/3), loss_upper="1/1000", exponent_lower="1/36000")


if __name__ == "__main__":
    if not __debug__:
        raise ValueError("run without -O")
    print(json.dumps(check(),indent=2,sort_keys=True))
