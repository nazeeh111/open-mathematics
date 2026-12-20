"""Test the Williams exchange from the actual ordinary ranks."""
from math import isqrt
from latin import audit, latin, prime, radius


def parameter(p):
    # b nearest to (1-1/sqrt(3))*p/2. Test using squares in integers.
    b = next(b for b in range(p//2 + 1)
             if 3*(p-2*b-1)**2 < p*p < 3*(p-2*b+1)**2)
    # j <= theta p/2 iff 8j <= p-p/sqrt(3).
    r = (p-isqrt(p*p//3)-1)//8
    assert 3*(p-8*r)**2 >= p*p
    assert p < 8*(r+1) or 3*(p-8*(r+1))**2 < p*p
    return b, r


def trial(p):
    n = p-1
    b, h = parameter(p)
    W = [radius(4*y+2*b+1, 4*p)//2 for y in range(p)]
    assert W[0] == b and sorted(W) == list(range(p))
    Q = [z-int(z>b) for z in W]
    for y in range(1, h+1):
        assert [Q[x % p] for x in (-2*y, -y, y, 2*y)] == [
            b-4*y, b-2*y, b+2*y-1, b+4*y-1]
    P = [[Q[a*y % p] for y in range(1, p)] for a in range(1, p)]
    T = [r.copy() for r in P]
    for y in range(1, p):
        if min(y, p-y) <= h:
            T[0][y-1], T[-1][y-1] = P[-1][y-1], P[0][y-1]
    latin(P)
    latin(T)
    orig, change, cost, mx0 = 0, 0, 0, 0
    errors = {}
    for t in range(2, p):
        D = sum(abs(a-b) for a, b in zip(P[0], P[t-1]))
        if t != p-1:
            hit = sum(1 <= j*t % p <= b for j in range(1, b+1))
            assert D == (p*p-1)//3-2*b+2*hit
        val = abs(3*D-n*p)
        errors[t] = val
        orig += val
        mx0 = max(mx0, val)
    assert orig*n % 2 == 0
    orig = orig*n//2

    def kernel(w):
        # J(w/(4p)), scaled by (4p)^2
        q = w % (4*p)
        return q*(4*p-q)

    def U(z):
        return kernel(4*z+4*b+2)-kernel(4*z)

    # Unchanged pairs consist of 1 and -1 together, and all pairs
    # avoiding both. Index the latter by the ratio of their multipliers.
    mx1 = max([errors[p-1]] + [errors[j*pow(i, -1, p) % p]
                               for i in range(2, p-1) for j in range(i+1, p-1)])
    gain = 0
    for t in range(2, p-1):
        diffs = []
        for i in (0, n-1):
            x = sum(abs(a-b) for a, b in zip(P[i], P[t-1]))
            y = sum(abs(a-b) for a, b in zip(T[i], T[t-1]))
            change += abs(3*y-n*p)-abs(3*x-n*p)
            cost += 3*abs(y-x)
            mx1 = max(mx1, abs(3*y-n*p))
            diffs.append(y-x)
        assert sum(diffs) == 0
        if t == 2:
            gain = diffs[0]
            assert gain == sum(8*y-2 for y in range(1, h+1))
        # The expansion is exact for W; allow one unit per distance per
        # selected cell for compression, at most 4 h units in a difference.
        e = sum(U((t-1)*j)-U((t+1)*j) for j in range(-h, h+1))
        assert abs(8*p*diffs[0]-e) <= 8*p*(4*h)
    assert abs(change) <= cost
    if p <= 73:
        assert audit(P, [], 0)[3:5] == (mx0, orig)
        assert audit(T, [], 0)[3:5] == (mx1, orig+change)
    return gain, orig, orig+change, mx0, mx1, cost


if __name__ == "__main__":
    count = 0
    for p in range(5, 201, 2):
        if prime(p):
            result = trial(p)
            if p in (23, 59, 89, 137, 199):
                print(p, "gain, 3I0, 3I1, 3E0, 3E1, 3L1", *result)
            count += 1
    print("Checked exchanges at", count, "prime-minus-one orders")
