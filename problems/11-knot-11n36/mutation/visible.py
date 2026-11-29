"""Test visible mutations in the fixed SnapPy diagram carrying the 11n44 band."""
from itertools import combinations

import networkx as nx
import snappy
from spherogram import Crossing, Link

K = snappy.Link("K11n44")
target = snappy.Link("K11n36").exterior()
pd = K.PD_code()
vertices = set(range(len(pd)))
half = {}
for i, row in enumerate(pd):
    for j, label in enumerate(row):
        half.setdefault(label, []).append((i, j))
edges = list(half.values())
feet = {pd[3][2], pd[7][3]}
graph = nx.Graph((a[0], b[0]) for a, b in edges)


def mutate(side, cut, permutation, reflect):
    crossings = [Crossing(i) for i in range(len(pd))]

    def attach(a, b):
        def index(port):
            i, j = port
            return (1-j) % 4 if reflect and i in side else j

        crossings[a[0]][index(a)] = crossings[b[0]][index(b)]

    for a, b in edges:
        if (a[0] in side) == (b[0] in side):
            attach(a, b)
    for i, (a, _) in enumerate(cut):
        attach(a, cut[permutation[i]][1])
    try:
        return Link(crossings)
    except ValueError as err:
        if 'planar' not in str(err):
            raise
        return None


def perimeter(side, band_inside):
    # Subdivide each of the two attaching edges at the band site, then
    # identify both subdivision vertices at the new half-twist crossing.
    total = 0
    for label, (a, b) in half.items():
        x, y = a[0] in side, b[0] in side
        total += (int(x != band_inside) + int(y != band_inside)
                  if label in feet else int(x != y))
    return total


def main():
    examined = 0
    found = []
    for size in range(2, len(pd)//2+1):
        for subset in combinations(sorted(vertices), size):
            side = set(subset)
            if not all(nx.is_connected(graph.subgraph(s)) for s in [side, vertices-side]):
                continue
            cut = [(a,b) if a[0] in side else (b,a) for a,b in edges
                   if (a[0] in side) != (b[0] in side)]
            if len(cut) != 4:
                continue
            examined += 1
            for pairing in [(1,0,3,2),(2,3,0,1),(3,2,1,0)]:
                for reflect in (False, True):
                    knot = mutate(side,cut,pairing,reflect)
                    if knot is None or len(knot.link_components) != 1:
                        continue
                    isometries = knot.exterior().is_isometric_to(target,return_isometries=True)
                    if any(iso.extends_to_link() for iso in isometries):
                        found.append((subset, pairing, reflect, perimeter(side,False),perimeter(side,True)))
    print("connected four-edge partitions examined:",examined)
    print("matches (small side, terminal permutation, reflect, band outside / inside cut sizes):")
    for match in found:
        print(*match)
    if not found:
        raise RuntimeError("No mutant recognized")


if __name__ == '__main__':
    main()
