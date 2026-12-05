"""Exact sufficient panel sizes for the owner-meridian packing construction.

Only the host and the fixed protected footprints are built. The grid side N
and its displacement budget are returned as numbers, without building its mesh.
"""

import argparse
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
from runpy import run_path

panel = run_path(str(Path(__file__).with_name("owner-panels.py")))


def cross(a, b):
    return tuple(a[(i+1)%3]*b[(i+2)%3] - a[(i+2)%3]*b[(i+1)%3] for i in range(3))


def ceiling(x):
    return -(-x.numerator // x.denominator)


def dyadic_lower(x):
    """Largest power of two no greater than a positive rational."""
    assert x > 0
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    power = F(2) ** exponent
    return power if power <= x else power / 2


def chart_derivatives(a, b, c):
    """Linear part of the chart taking (6,8),(-9,1),(1,-8) to a,b,c."""
    x = tuple(F(-16*(v-u) + 7*(w-u), 205) for u,v,w in zip(a,b,c))
    y = tuple(F(5*(v-u) - 15*(w-u), 205) for u,v,w in zip(a,b,c))
    assert all(-15*i - 7*j == v-u and -5*i - 16*j == w-u
               for i,j,u,v,w in zip(x,y,a,b,c))
    return x,y


def packing_budget(k, diameter, eta, area, ell, directions):
    """Given rational bounds, produce an odd N and maximum displacement H."""
    diameter, eta, area, ell = map(F, (diameter, eta, area, ell))
    assert k >= 2 and min(diameter, eta, area, ell, directions) > 0
    pairs = comb(k, 2)
    delta = area / (16 * directions * pairs * diameter)
    beta = eta * delta * ell / (2 * diameter**2)
    packing_side = 28*pairs/beta
    n = max(3, ceiling(diameter / delta), ceiling(packing_side))
    if n % 2 == 0:
        n += 1
    height = min(F(1), eta * delta * ell / (8 * diameter * n))
    # If a footprint meets the closed delta-strip of any bad line, its
    # entire grid cell belongs to the 2*delta-strip. Its area is at least area/N².
    assert diameter/n <= delta
    assert 4*delta*diameter*directions*pairs <= area/4
    # Mixed edges with width at least beta/N have disjoint intervals;
    # 2*pi < 7 bounds the number for each pair.
    assert 7*pairs*n/beta <= F(n*n,4)
    # Moving both edge endpoints by H, with actual owner axis fixed, costs
    # at most 3*D*H in the unnormalized transverse determinant.
    assert 3*diameter*height < eta*delta*ell/(2*n)
    return dict(delta=delta, beta=beta, N=n, H=height)


def pooled_budget(k, panels, diameter, eta, jacobian, edge_length, directions):
    # Calculate strip areas in the normalized square; transfer oriented
    # area with the chart Jacobian only once when estimating angular width.
    pairs = comb(k,2)
    delta = F(1, 12*directions*pairs)
    transverse = eta*jacobian*delta*edge_length
    beta = transverse/(2*diameter**2)
    n = max(3, ceiling(3/delta), ceiling(56*pairs/(panels*beta)))
    if n%2 == 0:
        n += 1
    height = min(F(1), transverse/(8*diameter*n))
    assert F(3,n) <= delta  # chart-square diameter 2*sqrt(2) < 3
    assert 4*delta*3*directions*pairs <= 1  # chart area is exactly 4
    assert 7*pairs*n/beta <= F(panels*n*n,8)
    assert 3*diameter*height < transverse/(2*n)
    return dict(delta0=delta, beta=beta, N=n, H=height)


def parameters(k, pooled=False):
    if k < 2:
        raise ValueError("use at least two marked owners")
    count = (2 if pooled else 1)*(k + 2*comb(k,2) + 1)
    points, _, panels = panel["host"](k, count)
    assert len(panels) == count
    # Every projection lies in its host triangle. The final points may
    # move up to one Euclidean unit from the projected host body.
    spans = [max(p[i] for p in points) - min(p[i] for p in points) for i in range(3)]
    diameter = F(ceiling(sum(spans)) + 2)
    normals = [panel["normal"](points, f) for f in panels]
    # Unit-normal triple products are bounded below using L1 norms.
    scaled = [tuple(x/sum(map(abs,v)) for x in v) for v in normals]
    if pooled:
        raw_eta = min(panel["cramer_ratio"](t) for t in combinations(scaled,3))
        n0 = 4*((count+3)//4)
        assert raw_eta >= F(1,1000*n0*n0)
        eta = dyadic_lower(raw_eta)
        assert F(1,2000*n0*n0) < eta <= raw_eta
    else:
        eta = dyadic_lower(min(abs(panel["det"](*t)) for t in combinations(scaled,3))/4)
    directions = len(panel["footprint_directions"]())
    template, triangles = panel["template"]()
    edges = {tuple(sorted(e)) for f in triangles[1:] for e in combinations(f,2)}
    differences = set()
    for shape in panel["shapes"]():
        xy = [panel["footprint"](p,shape) for p in template]
        for i,j in edges:
            diff = tuple(x-y for x,y in zip(xy[i],xy[j]))
            assert diff != (0,0)
            differences.add(diff)
    # Every chart permutation is allowed; protected edges scale by 2/N.
    areas, lengths = [], []
    for face in panels:
        for order in permutations(face):
            a,b,c = [points[i] for i in order]
            x,y = chart_derivatives(a,b,c)
            areas.append(4 * max(map(abs,cross(x,y))))
            if not pooled:
                for u,v in differences:
                    lengths.append(2 * max(abs(u*i+v*j) for i,j in zip(x,y)))
    # Independently check that the model roof square is inside the seam triangle.
    for a,b in product((-1,1),repeat=2):
        s,t = F(-16*(a-6)+5*(b-8),205), F(7*(a-6)-15*(b-8),205)
        assert min(s,t,1-s-t) > 0
    if pooled:
        jacobian = min(areas)/4
        edge_length = 2*min(max(map(abs, d)) for d in differences)
        result = dict(D=diameter, eta=eta, J0=jacobian, C0=edge_length, directions=directions)
        result.update(pooled_budget(k, count, diameter, eta, jacobian, edge_length, directions))
    else:
        area, ell = map(dyadic_lower, (min(areas),min(lengths)))
        result = dict(D=diameter, eta=eta, A_min=area, ell=ell, directions=directions)
        result.update(packing_budget(k, diameter, eta, area, ell, directions))
    n = result["N"]
    result["host_vertices"] = len(points)
    result["panels"] = len(panels)
    result["final_vertices"] = len(points) + len(panels) * ((n+1)**2 + 2*n*n*(len(template)-3))
    if pooled and k == 4:
        # Fixed exact regression for the ordered 34-panel host and finite template.
        assert (eta, jacobian, edge_length) == (F(1,4096), F(58,2578203), F(43312466,51180424439))
        assert result["delta0"] == F(1,15552)
        assert result["beta"] == F(628030757,268978251707534970137346048)
        assert n == 4232496557289571145
        assert result["H"] == F(628030757,569224762168954736195232035853884419190292480)
        assert result["final_vertices"] == 22535846101194834573170419064240587507484
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("k", nargs="?", type=int, default=4)
    parser.add_argument("--pooled", action="store_true", help="pool arc budgets across the doubled panel set")
    args = parser.parse_args()
    for key,val in parameters(args.k,args.pooled).items():
        print(f"{key} = {val}")
