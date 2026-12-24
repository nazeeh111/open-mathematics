"""Separate enclosure of the initial polynomial via expected shortfalls.

Instead of rounding the inverse coordinates separately, choose a parameter
between dyadic endpoints certified by the two integer comparisons below.
Use second differences of the expected shortfalls to test the polynomial.
"""
if not __debug__:
    raise SystemExit("enable assertions")

R = 1 << 14
D = 1 << 32
S = 1 << 256
size = R+4


def cell(i):
    value = 100*i-97*R
    # Floating point proposes a dyadic interval only.
    q = (value/(1903*R))**0.05
    for _ in range(5):
        q -= (q**19*(60+1843*q)-value/R)/(q**18*(1140+36860*q))
    k = int(q*D)
    target = value*D**20
    while R*k**19*(60*D+1843*k) > target:
        k -= 1
    while R*(k+1)**19*(60*D+1843*(k+1)) <= target:
        k += 1
    assert 0 <= k < D
    assert R*k**19*(60*D+1843*k) <= target < R*(k+1)**19*(60*D+1843*(k+1))
    a = 20*R*k**19//D**19
    b = 19*R*k**20//D**20
    c = -(-20*R*(k+1)**19//D**19)
    d = -(-19*R*(k+1)**20//D**20)
    assert i-size < b <= d < i and i-size < a <= c < i
    return a, b, c, d


def solve():
    # Entry j is the expected positive part of j minus the count.
    lo, hi = [None]*size, [None]*size
    for i in range(19*R+1):
        if 100*i <= 97*R:
            row = [0]+[S*j-(S//R)*i for j in range(1,22)]
            lo[i%size] = hi[i%size] = row
        else:
            a, b, c, d = cell(i)
            u, v = lo[c%size], lo[d%size]
            x, y = hi[a%size], hi[b%size]
            left = [0]+[(3*u[j]+97*v[j-1])//100 for j in range(1,20)]
            right = [0]+[-(-(3*x[j]+97*y[j-1])//100) for j in range(1,20)]
            known = [20*S-(S//R)*i, 21*S-(S//R)*i]
            lo[i%size], hi[i%size] = left+known, right+known
    return lo[19*R%size], hi[19*R%size]


def bounds():
    l, h = solve()
    assert all(0 <= a <= b for a, b in zip(l, h))
    results = []
    for order in range(3):
        w = [(-350)**(20-i)*(1, i-16, (i-16)*(i-17))[order]
             for i in range(21)]+[0, 0]
        factors = [w[j-1]-2*w[j]+w[j+1] for j in range(1,22)]
        inf, sup = 0, 0
        for a, b, f in zip(l[1:], h[1:], factors):
            inf += f*(a if f >= 0 else b)
            sup += f*(b if f >= 0 else a)
        results.append((inf//S, -(-sup//S)))
    print("Shortfall enclosures centered at 16", *results, flush=True)
    a, b, c = results
    upper = max(v*v+16*u*u-u*t for u in a for v in b for t in c)
    print("Scaled Laguerre expression at most", upper)
    assert upper < 0


if __name__ == "__main__":
    bounds()
