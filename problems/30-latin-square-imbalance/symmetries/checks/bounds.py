"""Exact arithmetic for the cut tests and the order-88 estimate. Python 3.10+."""
from fractions import Fraction as F


def require(test, *context):
    if not test:
        raise ArithmeticError(context)


def parameters(n, b):
    N = n + 1
    a = n * (n+3) // 3
    S = n * N // 2 - b * (n-b)
    R = n*n//4 + b
    require(0 <= 2*b <= n and n % 3 == 0)
    return N, a, S, R


def min_squares(size, total):
    """Minimum sum of squares of size integers with given sum."""
    require(size > 0)
    q, r = divmod(total, size)
    return (size-r)*q*q + r*(q+1)**2


def level_bound(n, b, L, F0, t):
    """Forced counts in the new column and some old columns at a top cut."""
    N = n + 1
    new = max(0, t+b-N)
    total = b*t-new
    u = N-t
    square = new*new
    if t <= L:
        return square + min_squares(n-L, total)
    if t == L+1 and total >= n:
        # Those L counts are now at most 1 and the mean is at least 1.
        return square + L + min_squares(n-L, total-L)
    if u <= F0:
        # For X_i < F0, all u low ranks occur in the b rows, apart from
        # the pivot row if X_i < u. Complement in those b rows.
        require(t > L+1)
        fixed_sum = F0*(b-u)+u
        fixed_sq = (F0-u)*(b-u)**2 + u*(b-u+1)**2
        return square + fixed_sq + min_squares(n-F0, total-fixed_sum)
    return square + min_squares(n, total)


def test_size(n, b):
    N, a, S, R = parameters(n, b)
    if b == 0:
        require(S-a+(n+1)//2-n > n-2, n, b)
        return "endpoint"
    B = 1 + (S-a+R-1)//(n-2)
    L = n-b-B
    F0 = max(0, b-B)
    if 2*L >= n:
        return "row"
    require(0 <= L and F0+L+1 < N)
    sq = sum(level_bound(n, b, L, F0, t) for t in range(1, N))
    scaled = N*sq - b*b*sum(t*t for t in range(1, N))
    require(6*scaled > N*b*n*(N+2-b), n, b, B, L, F0, scaled)
    return "cuts"


def large_end():
    # At n=96, b/n=1/4, L/n=(n-4)/(3n). After division by n^4,
    # the ratio in the rectangle test only increases with n.
    n = 96
    b = n//4
    L = F(n-4, 3)
    require(b*L*(L+1)**2*(2*L+1) > n*(n+1)*(n-L)*(n+3-b))


def lower_test(b, a, S, limit):
    n = 87
    p, q = 31, 30
    cap = F(a, 2) + F(a-S+86*29+2*limit, 85)
    require(cap > 0 and 9*cap*cap <= 16*105**3)
    W = 88*(88**2-1)//6 - S
    upper = q*(p-b)*(p-b+1)//2 + (b**3-b)//3
    upper += sum(i*min(q-i, i-1) for i in range(1, q))
    lower = p*q*(S-a-n) + F((p*q-105)*W, n) - 85*upper
    # 85Y + 60X >= lower
    return lower


def high_test(b, a, S, R, limit, start):
    n = 87
    N = 88
    B = 1 + F(S-a+R, n-2)
    V = F(b*n*(N+2-b), 6)
    V -= F(N, n)*sum((max(0, t+b-N)-F(b*t, N))**2 for t in range(1, N))
    require(V >= 0)
    E = F(0)
    W = F(0)
    seen = set()
    for sign in (1, -1):
        length = n-b-B if sign == 1 else b-B
        for t in range(1, n+1):
            weight = min(1, length+1-t)
            if weight <= 0:
                break
            cut = t if sign == 1 else N-t
            require(cut not in seen and t < n)
            seen.add(cut)
            mean = F(b*t*t, n) if sign == 1 else F((n-b+1)*t*t, n) - t
            E += weight*mean
            W += weight**2*F(t*(n-t), n)
    c = 1 - F(b, 85)
    x = E-limit+c*start
    gap = x*x - W*(V+start)
    require(x > 0 and gap > 0 and 2*c*x > W, b, start, x, gap)
    return gap


def order88():
    limit = 4047
    gaps = []
    for b in range(44):
        N, a, S, R = parameters(87, b)
        if b <= 18:
            f = lower_test(b, a, S, limit)
            if b <= 16:
                require(f > 85*limit, b, f)
                continue
            require(f >= 60*limit + 25*1200, b, f)
        start = 1200 if b <= 18 else 0
        gaps.append((high_test(b, a, S, R, limit, start), b))
    require(len(gaps) == 27)
    gap, b = min(gaps)
    require(4*N*(N-1) + 12*(limit+1) == 9*8800)
    print("All 44 insertions up to reflection at order 88 force I >= 8800.")
    print("Least squared gap in the second test", gap, "at b =", b)


if __name__ == "__main__":
    from collections import Counter
    counts = Counter()
    for n in range(12, 96, 3):
        for b in range(n//2 + 1):
            if (n, b) != (12, 6):
                counts[test_size(n, b)] += 1
    print("From 12 to 93, omitting (12,6)", dict(counts))
    large_end()
    order88()
