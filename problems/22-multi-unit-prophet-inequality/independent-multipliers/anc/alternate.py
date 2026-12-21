"""Second replay by integrating densities and using alternating series."""
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise SystemExit("assertions required")


def beta_layer(k, m, q, b):
    # Integrate at the exact crossing of p and q(p+(1-p)b).
    cross = q*b/(1-q+q*b)
    total = F(0)
    for j in range(m):
        i = k+j
        left = cross**(i+1)/(i+1)
        tail = b*(1-cross**i)/i + (1-b)*(1-cross**(i+1))/(i+1)
        total += (-1)**j*comb(m-1,j)*(left+q*tail)
    return total*m*comb(k+m-1,k-1)


def from_curvature(q):
    # k=2, M=3. Integrate the difference of the stop-loss functions
    # after changing c to y=x+b. The density constant is 30.
    x = (1-q)/q
    value = F(0)
    for lo, hi, p in [(F(0),F(17,33),0), (F(17,33),F(1),F(11,16))]:
        # b ( S(3-3b) - b^3 ) = -b^4 + p b (3b-17/11)
        for d, a in [(4,-1), (2,3*p), (1,-F(17,11)*p)]:
            for j in range(d+1):
                coeff = a*comb(d,j)*(-x)**(d-j)
                value += coeff*((x+hi)**(j-5)-(x+lo)**(j-5))/(j-5)
    return q*2*30*x**4*value


def example():
    def gap(q):
        old = 4*beta_layer(2,2,q,F(1))
        new = 5*(F(11,16)*beta_layer(2,3,q,F(17,33))+
                 F(5,16)*beta_layer(2,3,q,F(1)))
        return 3*(old-new)
    for j in range(1, 40):
        q = F(j,40)
        assert gap(q) == from_curvature(q)
    assert gap(F(1,20)) == F(5227154733,430014874240000)
    print("Independent beta-density and curvature integrals agree on 39 layers")
    count = 0
    for k in range(1,8):
        for m in range(2,9):
            for j in range(1,16):
                q = F(j,16)
                assert ((k+m)*beta_layer(k,m,q,F(m-1,m))
                        >= (k+m-1)*beta_layer(k,m-1,q,F(1)))
                count += 1
    print("Independent constant-removal checks", count)


def alternating_terms(x, n, atan=False):
    # The first omitted term and the whole tail alternate down in modulus.
    assert n % 2 == 0 and 0 < x < (1 if atan else n)
    def term(j):
        if atan:
            return (-1)**j*x**(2*j+1)/(2*j+1)
        return (-x)**j/factorial(j)
    lower = sum(term(j) for j in range(n))
    return lower, lower+term(n)


def bounds():
    a0, a1 = alternating_terms(F(1,5),16,True)
    b0, b1 = alternating_terms(F(1,239),6,True)
    pl, ph = 16*a0-4*b1, 16*a1-4*b0
    l, h = F("3.97488612219"), F("3.97488612220")
    v0, v1 = alternating_terms(2*l,72)
    w0, w1 = alternating_terms(2*h,72)
    # energy 2 iff b(1-v^2)+4b^2 v=4(1-v)^2, v=exp(-2b)
    assert l*(1-v0*v0)+4*l*l*v1 < 4*(1-v1)**2
    assert h*(1-w1*w1)+4*h*h*w0 > 4*(1-w0)**2
    assert h**2*(F(1,3)+4*v1/(1-v1)**2) < 6
    lo = 1-v1**2-4*h*v1
    hi = 1-w0**2-4*l*w0
    assert lo > 4*ph*h*(1-w0)**2*F(".14114471793")**2
    assert hi < 4*pl*l*(1-v1)**2*F(".14114471795")**2
    assert alternating_terms(F(7,5),24)[1] < F(1,4)
    assert alternating_terms(F(1,1000),6)[0]**2*(2*pl)*F(".4")**2 > 1
    assert 2*ph*F(7,54)*F("1.10")**2 < 1 < 2*pl*F(7,54)*F("1.12")**2
    # Upper bounds on W, W', W'' obtained by differentiating [v(1-v)]^3.
    e = F(1,1000)
    w = F(1,4)
    assert (1+14*(3*w*w/e)+49*(6*w+6*w*w)/e**2)*262144 < F(10**15,2)
    assert (F(11,25)-F(7,4)*F("1.12")*e-F(3,10)
            -(F("1.12")+F(".501")*256)/1024 == F(9357,800000))
    # Integrate the linearization error on the actual three supports.
    amplitudes = F(7,64)**2+F(1,16)+F(262144**2,4**16)
    derivative = 3*w*w/e + w**3
    curvature = alternating_terms(e,6)[0]
    radius = derivative**2/(2*curvature)
    mass = e*F(factorial(3)**2,factorial(7))
    linear = F(9357,800000)*alternating_terms(2*e,6)[0]*mass/16
    error = radius*amplitudes*e*(F("1.12")+256*F(".501")) + F("1.12")/512
    assert radius < 17710 and error < 40000
    assert linear-error*F(1,10**15) > F(486,10**11)
    print("Explicit perturbation gain verified")
    print("Energy equation, cost enclosure and perturbation checks passed")


if __name__ == "__main__":
    example()
    bounds()
