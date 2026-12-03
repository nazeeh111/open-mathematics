"""Certify the k+3 to k+4 draw comparison for 15 <= k < 1000."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
RATES = run_path(str(HERE.parent / "three-savings/verify.py"))["RATES"]
FOUR = run_path(str(HERE.parent / "four-savings/verify.py"))
S = 10**12
GRID = 32
TAIL = 14
FIRST, STOP = 15, 1000
# Test ratio 1 - LOSS/k at both horizons.
LOSS = Q(255, 1000)


def ceildiv(a, b):
    return -(-a // b)


def survival(num, den, t, upper):
    """Enclose S*(num/den)**t by positive fixed-point multiplication."""
    divide = ceildiv if upper else int.__floordiv__
    factor = divide(S*num, den)
    ans = S
    while t:
        if t & 1:
            ans = divide(ans*factor, S)
        factor = divide(factor*factor, S)
        t //= 2
    return ans


def capped_three(n, i, upper):
    """Outward integer bound for S*B_(n,3)(i/(GRID*n))."""
    den = GRID*n
    rest = den-i
    coeff = 3*rest**2 + 2*n*i*rest + n*(n-1)//2*i*i
    residual = survival(rest, den, n-2, not upper) * coeff
    return 3*S - (residual//den**2 if upper else ceildiv(residual, den**2))


def short_test(k):
    n = k+3
    den = 1000*n
    policy_den = n*den
    rates = [[int(1000*r)*(n+1) for r in row] for row in RATES]
    assert all(0 < a <= TAIL*den < policy_den for row in rates for a in row)
    visits = {}
    live = [0, 0, 0, S]
    for t in range(n):
        row = rates[(8*t+3)//n]
        cutoff = [0] + [policy_den if n-t <= j else row[j-1] for j in range(1,4)]
        for j in range(1,4):
            a = cutoff[j]
            visits[a] = visits.get(a,0) + live[j]
        live = [0]+[
            (live[j]*(policy_den-cutoff[j]) +
             (live[j+1]*cutoff[j+1] if j < 3 else 0)) // policy_den
            for j in range(1,4)
        ]

    # Downward-rounded visit masses give lower coverage at each endpoint.
    # Sweep the breakpoints to evaluate all grid numerators in linear time.
    sorted_visits = sorted((a*GRID, v) for a,v in visits.items())
    offset, slope, at = 0, sum(visits.values()), 0
    d = LOSS/k
    e, h = d.numerator, d.denominator
    gap_floor = ceildiv(S, 8*GRID**2)
    for i in range(TAIL*GRID+1):
        w = i*den
        while at < len(sorted_visits) and sorted_visits[at][0] <= w:
            cut, v = sorted_visits[at]
            offset += cut*v
            slope -= v
            at += 1
        coverage_lo = (offset+w*slope)//(GRID*policy_den)
        prophet_hi = capped_three(n,i,True)
        slack = GRID*(h*coverage_lo-(h-e)*prophet_hi)+S*e*(GRID*k-i)
        assert slack >= GRID*h*gap_floor, (k,i,"short interior")

    # F is the expected forced count. Exactly three rejections are made.
    nonforced_lo = sum(a*v for a,v in visits.items() if a<policy_den)//policy_den
    forced_hi = 3*S-nonforced_lo
    benchmark_lo = S*(k-TAIL)+capped_three(n,TAIL*GRID,False)
    assert h*forced_hi*(n-TAIL) <= e*n*benchmark_lo, (k,"short tail")


def long_test(k):
    n = k+4
    atoms = FOUR["ATOMS"]
    den = FOUR["SCALE"]
    total_rate = sum(l for _,l in atoms)
    assert total_rate < n*den and S%den == 0
    # Upper Bellman iteration on savings for four rejections.
    v = [0]*5
    for _ in range(n):
        old = v
        v = [0] + [old[j] + ceildiv(sum(
            l*max(0, a*(S//den)+old[j-1]-old[j]) for a,l in atoms
        ),n*den) for j in range(1,5)]
    # Lower savings prophet via an outward bound on each binomial lower tail.
    P = Q(0)
    for i,(a,_) in enumerate(atoms):
        rate = sum(l for _,l in atoms[i:])
        total = n*den
        rest = total-rate
        coeff = (4*rest**3 + 3*n*rate*rest**2
                 + n*(n-1)*rate**2*rest
                 + (n*(n-1)*(n-2)//6)*rate**3)
        residual_hi = ceildiv(survival(rest,total,n-3,True)*coeff,total**3)
        layer = Q(4*S-residual_hi,S)
        P += Q(a-(atoms[i-1][0] if i else 0),den)*layer
    exposure = Q(sum(a*l for a,l in atoms),den**2)
    base = k-exposure
    assert base+P > 0
    assert base+Q(v[4],S) < (1-LOSS/k)*(base+P), (k,"long")


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    for k in range(FIRST,STOP):
        short_test(k)
        long_test(k)
    print(f"All {STOP-FIRST} capacities {FIRST} through {STOP-1} pass at 1 - {LOSS}/k.")


if __name__ == "__main__":
    main()
