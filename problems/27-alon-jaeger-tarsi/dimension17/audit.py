"""Independent exact checks for the step to order seventeen.

Inputs are the two JSON certificates and the literal ordinary coefficient
list. No replay code is imported or executed. Geometric distance, girth,
blocking, and pair-multiplicity assertions remain hypotheses here.
"""
import ast
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import ceil, comb
from pathlib import Path

DATA = Path(__file__).resolve().parent


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def krawtchouk(n):
    """Rows indexed by input weight, columns by polynomial degree."""
    rows = []
    for a in range(n + 1):
        p = [1]
        for factor in [-1] * a + [4] * (n - a):
            p = [x + factor*y for x, y in zip(p + [0], [0] + p)]
        rows.append(p)
    for a, row in enumerate(rows):
        for i, col in enumerate(zip(*rows)):
            require(sum(x*y for x, y in zip(row, col)) == (a == i)*5**n,
                    ("MacWilliams inversion", n, a, i))
    require(rows[0] == [comb(n,i)*4**i for i in range(n+1)], "shells")
    return rows


def hyperplane(rho):
    # Count vectors by weight and dot product, scaling support entries to 1.
    counts = {(0, 0): 1}
    for j in range(15):
        out = defaultdict(int)
        for (weight, dot), count in counts.items():
            for x in range(5):
                out[weight + (x != 0), (dot + (x if j < rho else 0)) % 5] += count
        counts = out
    return [counts[w, 0] for w in range(16)]


def split(symmetric):
    """Build residuals on the *ordered* cells, then identify transpose pairs."""
    if symmetric:
        n, m, d, scale = 17, 17, 10, 10**30
        u, prices = json.loads((DATA / "split-ten.json").read_text())
        v = [0] * (m+1)
    else:
        n, m, d, scale = 14, 15, 9, 10**32
        u, v, prices = json.loads((DATA / "extra14.json").read_text())
    cells = list(product(range(n+1), range(m+1)))
    eq = [(i,j) for i,j in cells if not symmetric or 1 <= i <= j]
    require([len(u),len(v),len(prices)] == [n+1,m+1,len(eq)]
            and u[0] == v[0] == 0 and all(type(x) is int for x in u+v+prices),
            "multiplier shape or type")
    K, L = krawtchouk(n), krawtchouk(m)
    P, Q = K[0], L[0]
    size = 5**n
    # Start with the scaled target, subtract each priced equality.
    w = {(a,b): -u[a]-v[b] for a,b in cells}
    z = {(a,b): scale if a+b == 5 and (not symmetric or a < b) else 0
         for a,b in cells}
    for (i,j), y in zip(eq, prices):
        z[i,j] -= size*y
        for a,b in cells:
            w[a,b] += y * K[a][i] * L[b][j]

    def box(residual, dual, rho):
        # For symmetry, sum costs before minimising on each common interval.
        groups = defaultdict(int)
        for pair, coeff in residual.items():
            groups[tuple(sorted(pair)) if symmetric else pair] += coeff
        value = 0
        for (a,b), coeff in groups.items():
            if a == b == 0:
                lo = hi = 1
            elif a*b == 0:
                lo = hi = 4 if dual and not symmetric and (a,b) == (0,rho) else 0
            elif dual:
                lo, hi = 0, min((1 if symmetric else 5)*P[a], Q[b]) if a+b >= 5 else 0
            elif d <= a+b < n+m:
                lo, hi = 0, min(P[a], Q[b])
            else:
                lo = hi = 0
            value += min(coeff * lo, coeff * hi)
        return value

    results = {}
    for rho in ([None] if symmetric else range(5,16)):
        col = Q if symmetric else hyperplane(rho)
        if not symmetric:
            require(all(5*col[j] == Q[j]+4*L[rho][j] for j in range(m+1)),
                    ("column margins",rho))
        require(sum(P) == sum(col) == size, "size of code")
        rhs = sum(x*y for x,y in zip(u,P)) + sum(x*y for x,y in zip(v,col))
        results[rho] = rhs + box(w,False,rho) + box(z,True,rho)
    expected = (170031433148585931125038208760320 if symmetric
                else 30521279935147250757592541871882240)
    worst = min(results.values())
    minimisers = [r for r in results if results[r] == worst]
    require(worst == expected and (symmetric or 5 in minimisers), results)
    print("split", (n,m), "bound", worst, "/", scale,
          "" if symmetric else "minimising rho "+str(minimisers))
    return Fraction(worst,scale)


def ordinary():
    syntax = ast.parse((DATA / "replay.py").read_text())
    [coeff] = [ast.literal_eval(node.value)
               for fn in syntax.body if isinstance(fn,ast.FunctionDef) and fn.name == "ordinary"
               for node in fn.body if isinstance(node,ast.Assign)
               and any(isinstance(t,ast.Name) and t.id=="c" for t in node.targets)]
    require(6 <= len(coeff) <= 27 and all(type(x) is int for x in coeff), "coefficients")
    coeff += [0]*(27-len(coeff))
    f = [sum(x*y for x,y in zip(row,coeff)) for row in krawtchouk(26)]
    # W0 = V0 = 1, W1..W8 = W26 = V1..V4 = 0.
    require(max(f[9:26]) <= 0 and coeff[5] < 0 and min(coeff[6:]) >= 0, "signs")
    bound = (Fraction(f[0],5**12) - coeff[0]) / coeff[5]
    require(bound == Fraction(1064949506608,2982613235) and bound > 356, bound)
    print("ordinary bound", bound, "max f(9..25)", max(f[9:26]))
    return bound


def circuits(bound, length, per_pair, expected, symmetric=False):
    # Four scalar multiples of each minimal relation. The averaged graph
    # upper triangle retains half the words of odd weight five.
    minimum = ceil(bound / (2 if symmetric else 4))
    budget = per_pair * comb(length,2)
    maximum = budget // comb(5,2)
    require((minimum,maximum) == expected and minimum > maximum, (length,minimum,maximum))
    print(length, "labels, circuits", minimum, "required vs", maximum, "allowed,",
          minimum*10, "pair incidences vs", budget)


def geometry():
    # Homogeneous affine chart z=1. The six points at infinity are indexed
    # by the slope, with 5 reserved for the vertical direction.
    points = list(product(range(5),repeat=2)) + [(5,s) for s in range(6)]
    lines = [{(x,(s*x+b)%5) for x in range(5)} | {(5,s)}
             for s,b in product(range(5),repeat=2)]
    lines += [{(x,y) for y in range(5)} | {(5,5)} for x in range(5)]
    lines.append({(5,s) for s in range(6)})
    require(len(lines)==31 and all(len(line)==6 for line in lines)
            and all(sum(a in line and b in line for line in lines)==1
                    for a,b in combinations(points,2)), "projective incidence")
    frame = [(0,0),(1,1),(5,0),(5,5)]
    require(max(len(set(frame) & line) for line in lines)==2, "frame")
    # Augment the frame. Reject any prefix already witnessing four on a line.
    on = {p: [i for i,line in enumerate(lines) if p in line] for p in points}
    occupancy = [len(set(frame) & line) for line in lines]
    spare = [p for p in points if p not in frame]
    histogram = Counter()
    examined = 0

    def visit(chosen,start):
        nonlocal examined
        if len(chosen)==10:
            examined += 1
            # Vertices are collinear triples. Edges are disjoint pairs.
            # A bad edge extends to one triangle, since its four leftover
            # points cannot support two triples under the line bound.
            # Each triangle spoils exactly three edges.
            triples = [line.intersection(chosen)
                       for i,line in enumerate(lines) if occupancy[i]==3]
            later = [set() for _ in triples]
            for a,b in combinations(range(len(triples)),2):
                if triples[a].isdisjoint(triples[b]):
                    later[a].add(b)
            edges = sum(map(len,later))
            triangles = sum(len(t & later[b]) for t in later for b in t)
            histogram[edges - 3*triangles] += 1
            return
        needed = 10-len(chosen)
        for j in range(start,len(spare)-needed+1):
            p = spare[j]
            if any(occupancy[i] >= 3 for i in on[p]):
                examined += comb(len(spare)-j-1, needed-1)
                continue
            for i in on[p]:
                occupancy[i] += 1
            visit(chosen+[p],j+1)
            for i in on[p]:
                occupancy[i] -= 1

    visit(frame,0)
    require(examined==comb(27,6) and sum(histogram.values())==5978 and min(histogram)==6,
            (examined,histogram))
    print("frame completions",examined,"survivors",sum(histogram.values()),
          "partition histogram",dict(sorted(histogram.items())))


def small_checks():
    def griesmer(k,d):
        return sum((d+5**j-1)//5**j for j in range(k))
    require(griesmer(2,6)>6 and griesmer(3,7)>9 and griesmer(2,6)>7,
            "local relation and evaluation exclusions")
    require(all(griesmer(k,9)>2*k+3 for k in range(1,6)), "slack four")
    require(all(griesmer(k,9)>2*k+6 for k in [1,2]), "ten-point quotient")
    require(all(comb(r-1,5)>(2*r-13)*(r-5) for r in [7,8,9]), "weight nine")
    # Three distinct weight-five supports through one pair span a plane
    # after the compression argument. Their zero sets then cannot overlap.
    require([a for a in range(6,12) if 3*(a-5)<=a-2]==[6], "pair multiplicity")


if __name__ == "__main__":
    small_checks()
    circuits(split(False),29,1,(77,40))
    circuits(ordinary(),26,2,(90,65))
    circuits(split(True),34,1,(86,56),symmetric=True)
    geometry()
