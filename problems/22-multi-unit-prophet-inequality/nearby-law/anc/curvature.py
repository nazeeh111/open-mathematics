"""The curvature and the two transfer tests. Exact integers and directed bounds.

Use Python 3.10+. The original trial data and checker are in the adjacent
differences package. They are also included in this article's source archive.
"""
from hashlib import sha256
from io import StringIO
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
PIN = {
    "trial.txt": "3e0c1c724c7dab1bfac9d18e0ecba92488a79023e49618fca4d0339f4d485de7",
    "verify.py": "38fb0b4c4e58179169a5b5b58445c75d7dcbb98749fdcf6205d7ae11dc5e31c6",
}


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def unpack(encoded):
    """Undo three backward differences, separately for rates and node values."""
    lines = encoded.decode("ascii").splitlines()
    n = int(lines[0])
    require(n == 65536 and len(lines) == 2*n+2, "table length")
    text = [str(n)]
    for row, end, length in ((1, n+1, 2), (n+1, 2*n+2, 4)):
        state = [[0]*length for _ in range(3)]
        for line in lines[row:end]:
            values = list(map(int, line.split()))
            require(len(values) == length, "column count")
            for level in range(3):
                state[level] = values = [a+b for a, b in zip(state[level], values)]
            text.append(" ".join(map(str, values)))
    return ("\n".join(text)+"\n").encode("ascii")


class Trial:
    def __init__(self, raw):
        require(sha256(raw).hexdigest() == PIN["trial.txt"], "trial data")
        self.raw = raw

    def open(self):
        return StringIO(self.raw.decode("ascii"))


def base_files(base=None):
    if base is None:
        base = ROOT/"original"
        if not base.is_dir():
            base = ROOT.parents[1]/"adjacent-differences"/"anc"
    code = base/"verify.py"
    require(sha256(code.read_bytes()).hexdigest() == PIN["verify.py"], "trial checker")
    packed = base/"differences.txt"
    raw = unpack(packed.read_bytes()) if packed.exists() else (base/"trial.txt").read_bytes()
    return run_path(str(code)), Trial(raw)


def ceil(a, b):
    require(b > 0, "denominator")
    return -((-a)//b)


def check(lib, data):
    n, a, b, d, e, g, h, w, v = data
    require(n == 65536, "trial size")
    P, R, L, U = [lib[x] for x in ("P", "R", "L", "U")]
    require((P, R, L, U) == (10**14, 10**30, 83714008880000, 83714008960000),
            "normalization")
    N = n*n
    lo1, hi1 = lib["side"](n, a, g, d, 0)
    lo2, hi2 = lib["side"](n, b, h, e, 1)
    slopes = (a, b)
    lines = ((g, d), (h, e))
    # Each entry is row, initial index, final index (exclusive),
    # target weight, tau in units of 10^-7 and error ceiling in 10^-6.
    tests = ((0, 210, 65371, "one", 25, 340),
             (1, 1240, n, "rho", 40, 240),
             (0, 38000, n, "visit", 100, 85),
             (1, 38000, n, "visit", 60, 185))
    costs = [0]*len(tests)
    qlo = qhi = I0lo = I0hi = lower = upper = energy = diag = 0
    slope1 = slope2 = slope3 = 0
    require(210**2*10**7 < 103*N and 1240**2*10**6 < 359*N, "initial cells")
    require(65371**2*100000 > 99497*N and 38000**2*10000 < 3465*N, "last cells")
    require(P*216868 < 10**6*g[-1] < P*216869 and
            P*297592 < 10**6*h[-1] < P*297593, "terminal values")
    require(b[1240] < 40*P and a[65371]*1000 < 6*P and a[209] > 6*P, "rates")
    lower_w = [R*25//100, R*24//1000]
    upper_w = [R*30//100, R*32//1000]
    for i in range(n):
        t, s = i*i, (i+1)**2
        width = s-t
        wt, vt = w[i], v[i]
        left = [(W-R//500) for W in (wt, vt)]
        right = [(W+R//500) for W in (wt, vt)]
        if t*1000 < N <= s*1000:
            require(left[0]*100 > R*26 and right[0]*100 < R*28, "w near zero")
            require(left[1]*1000 > R*25 and right[1]*1000 < R*32, "v near zero")
        if t*1000 < N:
            left, right = lower_w, upper_w
        # An upper bound a_i <= 1.1 log(20/t_{i+1}) near zero.
        if i < 210:
            x, _ = lib["expminus"](10*a[i], 11*P)
            require(s*R <= 20*N*x, "initial logarithm")
        r = min((h[j]-g[j])*P//h[j] for j in (i, i+1))
        z = max(ceil((h[j]-g[j])*P, h[j]) for j in (i, i+1))
        require(0 <= r <= z <= P, "ratio")
        qlo += width*r
        qhi += width*z
        # Bound the three integrals of absolute logarithmic errors.
        u, y = (g[i]-g[i+1])*P, (h[i]-h[i+1])*P
        first = ((u//g[i])*N - width*a[i], ceil(u, g[i+1])*N - width*a[i])
        second = ((y//h[i])*N - width*ceil(b[i]*z, P),
                  ceil(y, h[i+1])*N - width*(b[i]*r//P))
        slope1 += max(-first[0], first[1])
        slope2 += max(-second[0], second[1])
        slope3 += max(second[1]-first[0], first[1]-second[0])
        for j, (row, start, end, label, tau, target) in enumerate(tests):
            if not start <= i < end:
                continue
            A, D = lines[row]
            c = slopes[row][i]
            if label == "visit":
                shift = tau*(P//10**7)
            else:
                weight = (P if label == "one" else z)
                shift = ceil(tau*weight*R, 10**7*left[row])
            require(0 < shift <= D[i], ("offset outside range", i, row))
            p = sum(lib["penalty"](A, D, c, shift, A[k], D[k]) for k in (i, i+1))
            costs[j] += width*right[row]*p

        # I_0 = beta times the integral a^3 exp(-a) g.
        exp_lo, exp_hi = lib["expminus"](a[i], P)
        weight = width*a[i]**3*(g[i]+g[i+1])
        I0lo += weight*exp_lo
        I0hi += weight*exp_hi

        # Inner and outer sums from the inverse time to one.
        if s*10000 >= 3465*N:
            require((a[i]+b[i])*width*4000 <= N*P, "trial variation")
            upper += width*(wt+55*(R//100000))
        if t*10000 >= 3484*N:
            lower += width*(wt-55*(R//100000))

        # Terms for comparing with the thinned optimizer. Ignore all
        # cells meeting the complement of [0.01,0.9].
        if 100*t >= N and 10*s <= 9*N:
            k = 64*(i//64)
            for xl, xh, W, H in (
                (lo1[k+64], hi1[k], left[0], g[i+1]*99945//100000),
                (lo2[k+64], hi2[k], left[1], (h[i+1]*99911-g[i]*100055)//100000)):
                require(min(W, H, xl) > 0 and xl <= xh, "contact interval")
                energy += t*width*W*H*xl
                # e^x/x has its minimum at 1. The scaled Taylor
                # polynomial through degree 18 is a rational lower bound.
                x = max(xl, min(P, xh))
                term, total = P, P
                for j in range(1, 19):
                    term = term*x//(P*j)
                    total += term
                diag += width*t*(N-s)*W**2*H*(P*total//x)
    # The integrated trial error is < 430 times 10^-12.
    for cost, (row, start, end, label, tau, target) in zip(costs, tests):
        common = 2*N*P*P*R
        bound = ceil((cost + 430*(common//10**12))*10**13, common*tau)
        print("Rate integral", row+1, label, "ceiling in millionths", bound, flush=True)
        require(bound <= target, ("rate bound", label, row, bound))
    for num, goal in zip((slope1, slope2, slope3), (25, 31, 55)):
        require(num*10**6 < goal*P*N, "logarithmic residual")
    require(34743*P*N < qlo*100000 <= qhi*100000 < 34747*P*N, "trial time")
    denom = 2*N*P**5*R
    require(15033*denom < 10**5*L*I0lo <= 10**5*U*I0hi < 15035*denom, "trial integral")
    # beta Pr(Gamma(2) <= x) = beta (1-(1+x) exp(-x)).
    exp_lo, _ = lib["expminus"](1068, 1000)
    _, exp_hi = lib["expminus"](1076, 1000)
    require(N*U*(1000*R-2068*exp_lo) < 1000*P*lower <= 1000*P*upper <
            N*L*(1000*R-2076*exp_hi), "terminal rate")
    print("Trial time in (0.34743, 0.34747). Terminal rate in (1.068, 1.076).")
    print("Trial integral in (0.15033, 0.15035).")
    print("Moment and diagonal lower floors in millionths",
          energy*10**6//(N*N*R*P*P), diag*10**6//(N**3*R**2*P*U))
    require(energy*100 > 8*N*N*R*P*P, "first moment")
    require(diag*1000 > 70*N**3*R**2*P*U, "diagonal")
    print("All new integral comparisons passed.")


def run(base=None):
    lib, trial = base_files(base)
    n, a, b, d, e, g, h = lib["table"](trial)
    w, v, cells = lib["advance"](n, a, b)
    lib["test_policy"](cells)
    _, j = lib["envelope"](d, e, g, h)
    gap = lib["gaps"](n, d, e, g, h)
    P, R, L, U = [lib[x] for x in ("P", "R", "L", "U")]
    defect = gap + ceil((d[-1]+e[-1])*R, P) - L*j//(P*P)
    require(P*(d[-1]+e[-1])*R + gap*P*P < U*j, "trial upper bound")
    require(0 < defect*10**12 < 430*R, "integrated trial error")
    print("Integrated error ceiling in trillionths", ceil(defect*10**12, R), flush=True)
    data = (n, a, b, d, e, g, h, w, v)
    lib["prove"](*data)
    check(lib, data)


if __name__ == "__main__":
    run()
