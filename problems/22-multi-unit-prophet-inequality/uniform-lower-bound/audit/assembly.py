"""Exercise the exact assembly on the archived inputs and a failing variation."""
from pathlib import Path as P
from runpy import run_path
from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from math import isqrt

if not __debug__:
    raise SystemExit("assertions required")


def reject(fun, text):
    try:
        with redirect_stdout(StringIO()):
            fun()
    except (AssertionError, ValueError, ArithmeticError, KeyError):
        print("Rejected", text)
        return
    raise ValueError("accepted " + text)


UNIT = 1 << 46
PRECISION = 10**18
ROOT = 1 << 120


def interval(data, output):
    """Enclose the normalized margin in units of 10^(-18)."""
    k, K, m, M = map(int, data[:4])
    _, _, value, charge = map(int, output)
    scale = k*m*(k+m)
    delta = 15015*scale-1500*m*m-10000*m*k-10300*k*k
    assert delta > 0
    a = isqrt(ROOT**2*k*m//(k+m))
    b = isqrt(ROOT**2*K*M//(K+M))
    assert a*a*(k+m) <= ROOT**2*k*m < (a+1)**2*(k+m)
    assert b*b*(K+M) <= ROOT**2*K*M < (b+1)**2*(K+M)
    c = 100000 * scale
    def numerator(z):
        return (UNIT*(delta*z+11750*k*m*m*ROOT)-c*ROOT*(value+charge))*PRECISION
    assert numerator(a) > 0
    offset = PRECISION//400
    return (offset+numerator(a)//(UNIT*c*(b+1)),
            offset-(-numerator(a+1)//(UNIT*c*b)))


def minimum(plan, output, regions):
    assert len(plan) == len(output) == 21118 and len(regions) == 58
    order = sorted((*interval(s, t), j)
                   for j, (s, t) in enumerate(zip(plan, output), 1))
    low, high, ident = order[0]
    assert low//10**9 == high//10**9 and high < order[1][0]
    costs = sorted((int(v[-1]), j) for j, v in enumerate(regions, 1))
    assert costs[0][0] < costs[1][0]
    gap, row = costs[0]
    return (low//10**9, ident, 150000 + 10**9*gap//UNIT, row)


def checks(root, rows1, bands1, rows2, bands2):
    a = run_path(str(root / "check.py"))
    b = run_path(str(root / "alternate/independent.py"))
    real = a["field"](root/"rectangles.txt")
    band = a["field"](root/"bands.txt")
    r, t = a["field"](rows1), b["data"](rows2)
    x, y = a["field"](bands1), b["data"](bands2)
    with redirect_stdout(StringIO()):
        a["rectangles"](real,r)
        a["bands"](band,x)
        b["rectangles"](real,t,defaultdict(list))
        b["bands"](band,y,defaultdict(list))
    print("Validated the two complete unmodified results")
    for name, rows, regions in (("first", r, x), ("second", t, y)):
        print("Least margins in billionths and rows", name, *minimum(real, rows, regions))
    j, = [i for i,q in enumerate(real) if q[:4] == ["5","5","17","17"]]
    for name, rows, f in (("first",r,lambda v,w:a["rectangles"](v,w)),
                          ("second",t,lambda v,w:b["rectangles"](v,w,defaultdict(list)))):
        # The value 0.36 clears the old shifted allowance and fails the printed 0.354.
        u = list(map(int,rows[j]))
        u[2] = 36*(1<<46)//100 - u[3]
        w = list(rows)
        w[j] = list(map(str,u))
        reject(lambda:f(real,w),name+" singleton charge above the stated bound")
        w = list(rows)
        i, c, v, fee = map(int,w[0])
        w[0] = list(map(str, [i, c, c-fee-1, fee]))
        reject(lambda:f(real,w),name+" insufficient corner margin")
        reject(lambda:f(real,rows[:-1]),name+" missing rectangle")
    for name, output, f in (("first",x,a["bands"]),
                            ("second",y,lambda s,t:b["bands"](s,t,defaultdict(list)))):
        w = [list(s) for s in output]
        # Keep the assembly identity, and leave a positive gap below the required one.
        v = int(w[0][11])//1024
        w[0][7] = str(int(w[0][7])+v)
        w[0][11] = str(int(w[0][11])-v*1024)
        reject(lambda:f(band,w),name+" small positive region margin")
        reject(lambda:f(band,output[:-1]),name+" missing region")
    print("Assembly mutation checks passed")


if __name__ == "__main__":
    root = P(__file__).resolve().parent.parent
    checked = root/"verified"
    checks(root/"anc", *(checked/name for name in
           ("rows.txt","regions.txt","second-rows.txt","second-regions.txt")))
