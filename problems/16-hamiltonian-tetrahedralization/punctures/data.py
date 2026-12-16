"""Exact homogeneous rows, triangulated bases and traversal witnesses.

The affine point of (x,y,z,w) is (x,y,z) divided by a positive linear
functional of all four entries. Consecutive characters label a simplex.
"""
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LOCAL = "pabcAXBYCZ"
RIM = "AXBYCZ"
BASE = "abc baX aAX aZA cbY bBY bXB acZ cCZ cYC".split()
INITIAL = [v + "p" for v in BASE]
PORTS = [a + b + "p" for a, b in zip(RIM, RIM[1:] + RIM[:1])]

AXES = dict(p=(0, 0, 0, 1), a=(1, 0, 0, 0), b=(0, 1, 0, 0), c=(0, 0, 1, 0))
ENDS = dict(t=(6, -6, 1, 3), l=(6, -4, -1, 4), r=(1, -5, 5, 4))


def rotate(u):
    i, j, k, w = u
    return k, i, j, w


def symmetric(a):
    x = (50, -11, -30, 10)
    return dict(AXES, A=a, X=x, B=rotate(a), Y=rotate(x),
                C=rotate(rotate(a)), Z=rotate(rotate(x)), **ENDS)


POINTS = {
    "aligned": symmetric((25, -5, 1, 2)),
    "sharp": symmetric((50, -10, 3, 4)),
    "two": dict(AXES, A=(1, -1, -1, 1), X=(440, -441, -503, 502),
                B=(-313, 327, 328, 502), Y=(-327, 0, 1546, 502),
                C=(486, -544, -55, 502), Z=(501, -553, -421, 502)),
    "reflex": dict(AXES, A=(-1, 1, -1, 1), X=(-16, 33, -17, 13),
                   B=(-19, 81, -4, 13), Y=(-20, -3, 32, 13),
                   C=(3, -8, 74, 13), Z=(147, -9, -8, 13),
                   t=(-4, 1, 2, 3), l=(-10, 1, 9, 8), r=(2, 1, -2, 4)),
}
CHART = dict(aligned=(1, 1, 1, 1), sharp=(1, 1, 1, 1),
             two=(23, 16, 6, 1), reflex=(1, 3, 1, 1))
FLAT = dict(aligned="ABap ACcp BCbp", sharp="", two="Yacp", reflex="")

# The three cones completing the local region on the ten labels.
CAPS = dict(aligned="AXZ BXY CYZ", sharp="AXZ BXY CYZ",
            two="AXZ BYZ CYZ", reflex="AXY BXY CYZ")
EXTERIOR = dict(
    aligned="AXpt AZpt BXYp CYZp Xlpt Zprt",
    reflex="AXpt AZpr BXYp CYZp XYpt Ylpt",
)
EXTERIOR["sharp"] = EXTERIOR["aligned"]
PUNCTURED = dict(
    aligned="Xlpt AXpt AXap Xabp BXbp BXYp BYbp Ybcp CYcp CYZp CZcp Zacp AZap AZpt Zprt",
    reflex="AZpr AZap Zacp CZcp CYZp CYcp Ybcp BYbp BXYp BXbp Xabp AXap AXpt XYpt Ylpt",
)
PUNCTURED["sharp"] = PUNCTURED["aligned"]
# A 2-to-3 flip affecting only exterior cells. The resulting path runs on
# the full polytope, without any obligation to preserve the old endpoints.
OUTSIDE_FLIP = dict(
    aligned="Zprt AZpt Alpt AXlt AXlp AXap AZap Zacp CZcp CYZp CYcp Ybcp BYbp BXYp BXbp Xabp abcp",
    reflex="AZpr AZap AXap Xabp abcp Zacp CZcp CYZp CYcp Ybcp BYbp BXbp BXYp AXYp AXYt AYpt Ylpt",
)
OUTSIDE_FLIP["sharp"] = OUTSIDE_FLIP["aligned"]
OTHER_APEX = dict(
    aligned="AXat AZat Zart Zapr YZap CYZa CZac CYac Yabc BYab BXab BXYa XYap Xalp Xalt alpt aprt",
    reflex="AXat Aapt Aapr AZar Zapr YZap CYZa CZac CYac Yabc BYab BXab BXYa XYat Yalt Yalp alpt",
)
OTHER_APEX["sharp"] = OTHER_APEX["aligned"]
