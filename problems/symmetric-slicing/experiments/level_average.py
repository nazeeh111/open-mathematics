"""Enclose the eight-dimensional level-average counterexample. Standard library."""
from fractions import Fraction as F
from math import comb

# For y in [1,2], use log y=2 atanh((y-1)/(y+1)).
# The tail starting at power 23 is at most 2/(23 * 3^23 * (1-1/9)).
SCALE = 10**14
TAIL = F(2, 23*3**23) * F(9,8)
ERR = 50 * (TAIL + F(1,SCALE))


def reduced(y):
    assert 1 <= y <= 2
    x = (y-1)/(y+1)
    # Round each of the eleven positive terms down by at most 1/SCALE.
    return F(sum((2*SCALE*x**k)//k for k in range(1,22,2)), SCALE)


LOG2 = reduced(F(2))


def ln(x):
    k = 0
    while x > 2:
        k += 1
        x /= 2
    while x < 1:
        k -= 1
        x *= 2
    assert abs(k) <= 7
    # Absolute error <= (|k|+1)*(TAIL+11/SCALE) <= ERR.
    return reduced(x)+k*LOG2


def integrand(r):
    s = r**4
    g8 = sum(s**i for i in range(8))
    g10 = g8+s**8+s**9
    p = sum(comb(i+2,2)*s**i for i in range(8))
    return (1-r**32)*(10*ln(g8)-ln(p)-7*ln(g10))/2


def check():
    assert 8*(TAIL+F(11,SCALE)) <= ERR
    a = F(1,32)
    d = 8
    m = (1+a)*d
    cx = (d+1)*(d+2)/((m+1)*(m+2))
    cy = m*(d+2)/(d*(m+2))
    offset = ln(1+a)-a/(1+a)+(ln(cx)+(d-1)*ln(cy))/2
    # Coefficient comparison. For 1 <= k <= 4 each kth derivative
    # of each positive polynomial is <= 36^k times the same polynomial.
    for poly in [[1]*8, [1]*10, [comb(i+2,2) for i in range(8)]]:
        assert sum(poly) <= 120
        for j in range(1,len(poly)):
            assert 4*j*poly[j] <= 36*poly[j-1]
    # The kth derivative of log P is bounded by c[k]*36^k.
    c = [5,1,2,6,26]
    B = 9*36**4*sum(comb(4,k)*c[k] for k in range(5))
    n = 1024
    w = [1]+[4 if j%2 else 2 for j in range(1,n)]+[1]
    assert sum(w)==3*n
    simpson = sum(t*integrand(F(j,n)) for j,t in enumerate(w))/(3*n)
    ans = offset+(1+a)*simpson
    err = (5+9*(1+a))*ERR+(1+a)*F(B,180*n**4)
    lo = (ans-err)*10**7//1
    hi = -((-err-ans)*10**7//1)
    assert F(17368,10**8)<ans<F(17370,10**8)
    assert F(559,10**8)<err<F(560,10**8)
    assert 1679 <= lo < 1682 and 1791 <= hi < 1795
    print("dimension 8, density proportional to (1-|x|)^(1/4) on a double cone")
    print("Simpson panels",n//2,"fourth derivative bound",B)
    print("0.00016 < mean H(level) - H(law) < 0.00019")


if __name__=="__main__":
    check()
