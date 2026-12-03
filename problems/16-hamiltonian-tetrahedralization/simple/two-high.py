"""Construct a vertex-only Hamiltonian cone for at most two nonsimple vertices."""
import argparse
import json
from itertools import permutations, product
from pathlib import Path

from cone import assemble, disk_at, incidence, require
from one_high import one_high


def two_high(facets):
    owners, incident = incidence(facets)
    high = sorted(v for v, fs in incident.items() if len(fs) > 3)
    require(len(high) <= 2, "expected at most two nonsimple vertices")
    if len(high) < 2:
        return one_high(facets)

    for apex, apex_facets in sorted(incident.items()):
        if len(apex_facets) != 3:
            continue
        disk, rim_edges, rim, neighbors = disk_at(facets, owners, incident, apex)
        chords = [(u, v) for u, v in set(owners) - set(rim_edges) if u in rim and v in rim]
        interior_high = sorted(set(high) - rim)
        for red_face in sorted(apex_facets):
            red = set(facets[red_face])
            if any((u in red) == (v in red) for u, v in chords):
                continue
            for order in permutations(interior_high):
                for shades in product(range(2), repeat=len(order)):
                    color = {v: int(v in red) for v in rim}
                    for v, shade in zip(order, shades):
                        if sum(color.get(w) == shade for w in neighbors[v]) > 1:
                            break
                        color[v] = shade
                    else:
                        for v in sorted(neighbors.keys() - color.keys()):
                            shade = int(sum(color.get(w) == 1 for w in neighbors[v]) <= 1)
                            require(sum(color.get(w) == shade for w in neighbors[v]) <= 1,
                                    "remaining vertex is not simple")
                            color[v] = shade
                        return {**assemble(apex, disk, rim_edges, color),
                                "exceptional_vertices": high, "red_facet": red_face}
    raise AssertionError("no witness for the two-exception theorem")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    item = json.loads(args.input.read_text())
    print(json.dumps(two_high(item["facets"] if isinstance(item, dict) else item), indent=2))
