"""Cross-check the browser's numbers with the rational tree and all real layers."""
from fractions import Fraction as Q
from pathlib import Path
from runpy import run_path
from subprocess import check_output
import json

root = Path(__file__).resolve().parents[1]
m = run_path(str(root/"anc/four.py"))
blocks = m["rows"]()


def ratio(q, t, p):
    if q == 0:
        q = Q(1, 10**15)
    return ((1-p)*m["base"](blocks, q)[0]+p*m["static"](q, t))/m["prophet"](q)


def verify(t, p, target, y, probe):
    # Check the plotted minimum by bounding every affine piece with a
    # single tangent to the scaled prophet polynomial. Here target and y
    # are the displayed candidate ratio and its layer, from JavaScript.
    need = target-Q(1, 10**10)
    if abs(ratio(y, t, p)-target) > Q(1, 10**10) or abs(
            ratio(Q("0.2164"), t, p)-probe) > Q(1, 10**10):
        raise ValueError("wrong displayed value")
    cuts = sorted(set([Q(0), t, Q(1)] + [x/u for u, _, x, _, _, _ in blocks if u]))
    def reward(q):
        return (1-p)*m["base"](blocks, q)[0]+p*m["static"](q, t)
    for lo, hi in zip(cuts, cuts[1:]):
        a, b = reward(lo), reward(hi)
        slope = (b-a)/(hi-lo)
        # The smallest difference is where the slopes agree, or at
        # an endpoint. Bisection selects a tangent, then both endpoints
        # certify the full closed interval without a numerical tolerance.
        l, h = lo, hi
        for _ in range(50):
            z = (l+h)/2
            d = 4-12*z**2+8*z**3
            if slope >= need*d:
                h = z
            else:
                l = z
        if not lo:
            z, d = Q(0), Q(4)
        for q, r in ((lo, a), (hi, b)):
            if r < need*(m["prophet"](z)+d*(q-z)):
                raise ValueError("missed minimum")


if __name__ == "__main__":
    values = json.loads(check_output(["node", "audit/check-curve.cjs"], cwd=root),
                        parse_float=Q, parse_int=Q)
    if {k: tuple(x) for k, x in values["decisions"].items()} != m["ROWS"]:
        raise ValueError("wrong input table")
    for case in values["cases"]:
        verify(*case)
    if len(values["cases"]) != 16:
        raise ValueError("missing chart test")
    print("All nine rows and the no-script curve match.")
    print("Checked the chart at 201 mixing probabilities.")
    print("Checked preset, slider, resize and click handlers with simulated inputs at eight widths.")
    print("The 16 tested minima agree to within 10^-10 by rational bounds on all layers.")
