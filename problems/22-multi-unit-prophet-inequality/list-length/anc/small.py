"""An exact check of the rounding condition at the small horizons."""
from functools import lru_cache


def check(n, L):
    K, J = L**n, (L+1)**n
    A = L*(K-(L-1)**n)-K
    B = (L+1)*(J-K)-J
    den = L*(B*K-A*J)

    @lru_cache(None)
    def num(i):
        return A*(i*(i+1)**n + (L-i)*i**n) - B*L*i**n

    # The objective first increases then decreases.
    lo, hi = 0, L-1
    while lo < hi:
        m = (lo+hi)//2
        if num(m) < num(m+1):
            lo = m+1
        else:
            hi = m
    w = num(lo)
    if w < 0 or den <= 0:
        raise ArithmeticError("coefficient")
    # u/v is L**n times the iterate, including the new additive term.
    u, v, add = w*K, den, w*K
    for _ in range(n-1):
        lo, hi = 1, L-1
        while lo < hi:
            m = (lo+hi)//2
            if v*(m*(m+1)**n - (m+1)*m**n) >= u:
                hi = m
            else:
                lo = m+1
        i = lo
        add *= i
        u, v = L*(u+v*i**n) + add, v*i
    if u >= A*v:
        raise ArithmeticError((n, L, w, den, u, v, A))


def run(bound=96):
    count = 0
    for n in range(2, bound):
        for L in range(max(3, 5*n//8+1), (50 if n<=4 else 8)*n):
            check(n, L)
            count += 1
    print("Short horizons checked", count)


if __name__ == "__main__":
    run()
