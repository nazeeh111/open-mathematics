"""Enclose the exact optimal moved fraction for one selection."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path

scalar = run_path(str(Path(__file__).resolve().parents[1]/"single-unit-transfer/verify.py"))
scale = scalar["SCALE"]
orbit = scalar["enclosed_orbit"]


def inverse_tail(degree, target):
    lo, hi = Q(0), Q(1)
    for _ in range(65):
        mid = (lo+hi)/2
        if 1-(1-mid)**degree < target:
            lo = mid
        else:
            hi = mid
    return lo,hi


def main():
    for n in (10,20,40,80):
        a = scalar["approximate_parameter"](n)
        step = scalar["BRACKET_STEP"]
        assert orbit(n,a-step,a-step)[-1][1] < scale < orbit(n,a+step,a+step)[-1][0]
        low, high = [1+Q(s,scale) for s in (a-step,a+step)]
        mlo = inverse_tail(n-1,low/n)[0]
        mhi = inverse_tail(n-1,high/n)[1]
        elo = inverse_tail(n,low/(n+1))[0]
        ehi = inverse_tail(n,high/(n+1))[1]
        assert 0 < elo <= ehi < mlo <= mhi
        lo = n*(1-ehi/mlo)
        hi = n*(1-elo/mhi)
        print(n, int(10000*lo), int(-(-10000*hi//1)))


if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
