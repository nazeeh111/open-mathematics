"""A rational special case of the nested construction, using rounded corners."""
from fractions import Fraction as Rat
from itertools import combinations
import argparse
import json

from geometry import homogeneous, tri, edge, cyc, signed
from check import audit

if not __debug__:
    raise SystemExit("Run without Python optimization")


def build(depth):
    opening = (0, 1, 2)
    U = list(opening)
    planar = [(Rat(1), Rat(0)), (Rat(0), Rat(1)), (Rat(-1), Rat(-1))]
    q = [homogeneous((x, y, 0)) for x, y in planar]
    annuli = []

    for level in range(1, depth+1):
        # The origin stays interior. Scale by 1/3, moving old vertices
        # a little farther inwards than their edge midpoints.
        shrink = 1-Rat(1, 10**(2*level))
        height = 1-Rat(1, 10**(4*level))
        V = []
        for i, j in cyc(U):
            x, y = planar[i]
            z, w = planar[j]
            for X, Y in ((x*shrink/3, y*shrink/3), ((x+z)/6, (y+w)/6)):
                V.append(len(q))
                planar.append((X, Y))
                q.append(homogeneous((X, Y, height)))
        assert all(signed(q, i, j, k) > 0 for i, j, k in combinations(V, 3))
        C = []
        for i, (u, r) in enumerate(cyc(U)):
            C.extend((tri(u, V[2*i-1], V[2*i]), tri(u, V[2*i], V[2*i+1]),
                      tri(u, r, V[2*i+1])))
        annuli.append(C)
        U = V
    points = [(2*x, 2*y, 2*g, 2*d-g) for x, y, g, d in q] + [(0, 0, -2, 1)]
    p = len(q)

    def path(j, a, b):
        if j < len(annuli):
            row = annuli[j]
            left, right = 3*a+2, 3*b+2
            first = [row[k % len(row)] for k in range(left, right+(left>right)*len(row))]
            last = [row[k % len(row)] for k in range(right, left+(left<right)*len(row))]
            return first+path(j+1, 2*b, 2*a)+last[::-1]
        ring = U[a+1:]+U[:a+1]
        target = edge(U[b], U[(b+1) % len(U)])
        order = []
        while len(ring) > 3:
            if ring[0] not in target:
                order.append(tri(ring[-1], ring[0], ring[1]))
                del ring[0]
            else:
                assert ring[-1] not in target
                order.append(tri(ring[-2], ring[-1], ring[0]))
                ring.pop()
        order.append(tri(*ring))
        assert set(target) <= set(order[-1])
        return order

    order = path(0, 2, 0)
    return dict(points=points, opening=opening, sphere=[opening]+order,
                facet=U, path=[(*f, p) for f in order], marks=[[p, 0, 2], [p, 0, 1]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=argparse.FileType("x"))
    args = parser.parse_args()
    certificate = build(3)
    assert audit(certificate, full=True) == 0
    if args.write:
        json.dump(certificate, args.write, separators=(",", ":"))
        args.write.write("\n")
    print("Nested rims 3, 6, 12, 24:", len(certificate["points"]),
          "vertices,", len(certificate["path"]), "cells.")
