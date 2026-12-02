"""Check the minimum number of sites for a simplicial Perles projection.

From a vertex of a convex 3-hull, choose a rational plane strictly separating
it from the other vertices if the realization is rational. Project the other
vertices along rays from that vertex to the plane. The projected labels are
distinct by extremality. A supporting line of the projected points containing
three or more labels yields a nonsimplicial supporting plane through the apex.

To check every affine presentation of the nine-point Perles configuration,
first take HVUW as the line at infinity and affinely normalize A, B, E to
(0,0), (1,0), (0,1). Parallelisms at H,V give C=(x,1) and D=(1,w).
The parallel lines through U and W give respectively (x-1)w=1 and (w-1)x=1.
Thus w=x and x*x=x+1, fixing each of H,V,U,W too. Only the two real roots
occur. This normalization is projective and need not preserve the outer face.

An affine chart on homogeneous representatives p_i is a functional d with
all d.p_i nonzero. Its side tests depend only on the signs of these values up
to simultaneous reversal. The nine projective lines d.p_i=0 cut the chart
space into 26 regions. Indeed the number of regions of such an essential
projective line arrangement is 1+sum_q(m_q-1) over its intersection points.
This follows by inserting lines in succession, each additional projective
line adding as many regions as it has distinct intersections with previous
lines (equivalently count the antipodal spherical regions). The multiplicities
m_q are the sizes of the planar lines determined by our nine points: eight
triples, one quadruple, and six ordinary pairs. The code enumerates 26
distinct realizable signs at each root, so no other chart can intervene.

Every region has at least one rich supporting line for the nine points alone.
Consequently a simplicial hull realizing those nine projective points from an
apex needs at least eleven vertices, even without any sphere condition.
The eleventh point below removes their remaining rich supporting line.
"""
from collections import Counter
from fractions import Fraction
import json

from decision import IsolatedRoot, trim, verify_path
from inscribed import Golden, check_hull, cone_path, lift
from plane import LABELS, RICH_LINES, planar_points, verify_incidences


def cross(p, q):
    return tuple(p[(i+1) % 3]*q[(i+2) % 3] - p[(i+2) % 3]*q[(i+1) % 3]
                 for i in range(3))


def dot(p, q):
    return sum(x*y for x, y in zip(p, q))


def chart_census(phi):
    points = planar_points(phi)
    verify_incidences(points)
    points = [(x, y, Golden.coerce(1)) for x, y in points]
    field = IsolatedRoot([-1, -1, 1], [1, 2])

    def signs(direction):
        values = [dot(direction, p) for p in points]
        return [field.sign(trim((v.a, v.b))) for v in values]

    charts = set()
    for i, p in enumerate(points):
        final = signs(p)
        for j, q in enumerate(points):
            if i == j:
                continue
            center = cross(p, q)
            first = signs(center)
            second = signs(cross(center, p))
            # d = center + s*epsilon*(center cross p) + t*epsilon^2*p
            # for all sufficiently small positive epsilon.
            for s in (-1, 1):
                for t in (-1, 1):
                    sample = [x or s*y or t*z for x, y, z in zip(first, second, final)]
                    if not all(sample):
                        raise ValueError("chart contains a point at infinity")
                    charts.add(tuple(value*sample[0] for value in sample))
    if len(charts) != 26:
        raise ValueError("chart search did not exhaust the projective regions")

    rich_sides = [signs(cross(points[LABELS.index(line[0])], points[LABELS.index(line[1])]))
                  for line in RICH_LINES]
    histogram = Counter()
    for chart in charts:
        # Normalize each p by 1/(d.p) to put it in d.p=1. The signs of a
        # fixed line functional on that affine plane now give its two sides.
        supports = 0
        for sides in rich_sides:
            values = {a*b for a, b in zip(sides, chart)} - {0}
            if len(values) == 1:
                supports += 1
        histogram[supports] += 1
    if histogram != {1: 3, 2: 16, 3: 7}:
        raise ValueError(f"unexpected chart census {histogram}")
    return dict(sorted(histogram.items()))


def build(phi):
    # Change from the original chart z+x+y to 3z-x-y. A single additional
    # point beyond x+y=-1 removes the last rich supporting line.
    points = []
    for x, y in planar_points(phi):
        denominator = 3 - 4*x - 4*y
        points.append((x/denominator, y/denominator))
    verify_incidences(points)
    points.append((Golden.coerce(-3), Golden.coerce(-5)))
    return lift(points, "".join(LABELS) + "X")


def main():
    phi = Golden(Fraction(0), Fraction(1))
    histograms = [chart_census(t) for t in (phi, Golden.coerce(1)-phi)]
    n, signs, facets = check_hull(build(phi))
    pole, path = cone_path(n, facets)
    report = verify_path(n, signs, path)
    print(json.dumps({**report, "strict_facets": len(facets), "pole": pole,
                      "path": path, "charts_by_rich_support_count": histograms}))


if __name__ == "__main__":
    main()
