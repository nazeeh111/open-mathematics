"""Enclose the first three cumulative masses relative to the top atom for k=1."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction

scalar = run_path(str(Path(__file__).parent / "single-unit-transfer/verify.py"))
scale = scalar["SCALE"]
orbit = scalar["enclosed_orbit"]
for n in (10,20,40,80):
    a = scalar["approximate_parameter"](n)
    step = scalar["BRACKET_STEP"]
    assert orbit(n,a-step,a-step)[-1][1] < scale < orbit(n,a+step,a+step)[-1][0]
    bounds = orbit(n,a-step,a+step)
    for level in (1,2):
        low, high = bounds[n-1-level]
        top_low, top_high = bounds[n-1]
        assert top_high < scale
        lower = Fraction(scale-high,scale-top_low)
        upper = Fraction(scale-low,scale-top_high)
        assert lower <= upper
        print(n, level, int(100000*lower), int(-(-100000*upper//1)))
