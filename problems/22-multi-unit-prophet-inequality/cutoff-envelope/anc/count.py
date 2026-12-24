"""A reachable failure of log-concavity at a bounded action.

Check the eight algebraic inequalities for the interval of cutoffs,
then enclose the polynomial coefficients independently at p = 1/1000.
Only integer operations and rational arithmetic are needed.
"""
from fractions import Fraction as Q

if not __debug__:
    raise SystemExit("enable assertions")


def thresholds():
    """The third coordinate specifies strict comparison h_p(x) > y."""
    q = Q(1, 1000)
    for p, rows in [
        (0, [(283, 344, False), (344, 400, False), (100, 183, False)]),
        (q, [(288, 347, True), (347, Q(4017, 10), True),
             (75, 160, True), (160, 233, True), (233, 288, True)]),
    ]:
        for a, b, greater in rows:
            x, y = Q(a, 100), Q(b, 100)
            s = ((y - p*x)/(1-p) - 1)/20
            assert s > 0
            delta = (x/21)**21 - s**20
            assert delta != 0 and (delta > 0) == greater
    assert (1-q)**2*(Q(12, 100)-2*q) > Q(11, 100)
    assert 9*q < Q(11, 400)
    print("Eight transition bounds and the uniform probability test passed")


# All masses are on this grid, including both ends of each enclosure.
S = 10**12


def before(i, j):
    """Test h_{1/1000}(i/S) <= j/S by raising to the 20th power."""
    t = 1000*j-i-999*S
    return t >= 0 and i**21*(20*999)**20 <= S*21**21*t**20


def root(j):
    l, r = 0, 21*S+1
    assert before(l, j) and not before(r, j)
    while r-l > 1:
        i = (l+r)//2
        if before(i, j):
            l = i
        else:
            r = i
    return l


def children(y):
    a, b = y
    assert 999*S <= 1000*a <= 1000*b <= 21000*S
    l, r = root(a), min(21*S, root(b)+1)
    z = max(0, (1000*a-r-999*S)//999), (1000*b-l-999*S+998)//999
    assert 0 <= z[0] <= z[1] <= 20*S+1
    return (l, r), z


def distribution(y):
    """Independent tree enumeration, without using the path bounds."""
    low = [Q(0) for _ in range(8)]
    high = list(low)

    def visit(u, prob, rejects, depth):
        assert depth < len(low)-1
        a, b = u
        if 1000*b < 999*S:
            low[rejects] += prob*Q(S-b, S)
            high[rejects] += prob*Q(S-a, S)
            low[rejects+1] += prob*Q(a, S)
            high[rejects+1] += prob*Q(b, S)
            return
        left, right = children(u)
        visit(left, prob/1000, rejects, depth+1)
        visit(right, prob*999/1000, rejects+1, depth+1)

    visit(y, Q(1), 0, 0)
    assert sum(low) <= 1 <= sum(high)
    return low, high


def replay():
    y = (21*S, 21*S)
    for _ in range(17):
        y = children(y)[1]
    for _ in range(2):
        y = children(y)[0]
    assert 283*S < 100*y[0] <= 100*y[1] < 288*S
    print("Reachable mass in trillionths", *y)
    lo, hi = distribution(y)
    assert hi[1]**2 < lo[0]*lo[2]
    assert lo[0] >= Q(1, 4*10**9) and hi[1] <= Q(3, 10**6)
    assert lo[2] > Q(11, 100)
    for j in range(3):
        print("Coefficient", j, "in trillionths", lo[j]*S//1, -(-hi[j]*S//1))
    print("Strict failure of log-concavity")


if __name__ == "__main__":
    thresholds()
    replay()
