"""Test the count polynomial at the initial state by cumulative probabilities.

The first rejection always takes 20 to 19. All tests concern the factor
at 19, with selection probability 3/100 and rejection probability 97/100.
"""
if not __debug__:
    raise SystemExit("enable assertions")

R, S = 10**4, 10**75
N = R+2


def below_w(x, i):
    t = 100*i-3*x-97*R
    return t >= 0 and x**20*(97*19)**19 <= R*20**20*t**19


def below_z(x, i):
    t = 100*i-97*(R+x)
    return t >= 0 and R*x**19*60**20 <= 19**19*t**20


def enclose():
    lower = [None]*N
    upper = [None]*N
    a = b = 0
    for i in range(19*R+1):
        if 100*i <= 97*R:
            lower[i%N] = upper[i%N] = [S-(S//R)*i]+[S]*20
            continue
        while below_w(a+1, i):
            a += 1
        while below_z(b+1, i):
            b += 1
        assert below_w(a, i) and below_z(b, i)
        assert i-N < b <= a and a+1 < i
        left = lower[(a+1)%N]
        right = lower[(b+1)%N]
        lower[i%N] = [(3*left[j]+(97*right[j-1] if j else 0))//100
                      for j in range(20)]+[S]
        left, right = upper[a%N], upper[b%N]
        upper[i%N] = [(3*left[j]+(97*right[j-1] if j else 0)+99)//100
                      for j in range(20)]+[S]
    u, v = lower[19*R%N], upper[19*R%N]
    assert all(0 <= l <= h <= S for l, h in zip(u, v))
    return [(max(0, u[j]-(v[j-1] if j else 0)),
             v[j]-(u[j-1] if j else 0)) for j in range(21)]


def interval(mass, f):
    lo = hi = 0
    for i, (a, b) in enumerate(mass):
        assert 0 <= a <= b <= S
        mult = f(i-15)*(-350)**(20-i)
        lo += min(mult*a, mult*b)
        hi += max(mult*a, mult*b)
    return lo//S, -(-hi//S)


def check():
    coeffs = enclose()
    assert sum(a for a, b in coeffs) <= S <= sum(b for a, b in coeffs)
    a = interval(coeffs, lambda i: 1)
    b = interval(coeffs, lambda i: i)
    c = interval(coeffs, lambda i: i*(i-1))
    print("Cumulative probability enclosures", a, b, c, flush=True)
    assert -5300 <= a[0] <= a[1] <= -1200
    assert -4100 <= b[0] <= b[1] <= 4100
    assert c[1] <= -85000
    test = max(4100**2+15*x*x+85000*x for x in (-5300, -1200))
    assert test < 0
    print("Scaled Laguerre expression at most", test)


if __name__ == "__main__":
    check()
