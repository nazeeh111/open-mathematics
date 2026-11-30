"""Hamiltonian vertex tetrahedralization when at most one vertex is nonsimple."""

import argparse
import json
from collections import defaultdict
from pathlib import Path

from cone import assemble, construct, disk_at, incidence, require


def select(facets, owners, incident, x):
    around_x = {b if a == x else a for a, b in owners if x in (a, b)}
    for c, facet in enumerate(facets):
        candidates = sorted(around_x & set(facet))
        if x not in facet and len(candidates) >= 2:
            return candidates[0], c, "shared neighbor facet"

    dual = defaultdict(set)
    for a, b in owners.values():
        dual[a].add(b)
        dual[b].add(a)
    for (v, _), (a, b) in owners.items():
        if (
            a not in incident[x]
            and b not in incident[x]
            and len(dual[a] & dual[b]) == 2
        ):
            (c,) = incident[v] - {a, b}
            return v, c, "interior dual edge"
    raise ValueError("no qualifying edge in the triangulated dual disk")


def one_high(facets):
    owners, incident = incidence(facets)
    high = [v for v, faces in incident.items() if len(faces) != 3]
    if not high:
        return construct(facets)
    require(
        len(high) == 1 and len(incident[high[0]]) >= 4,
        "expected at most one nonsimple vertex",
    )
    (x,) = high
    apex, c, reason = select(facets, owners, incident, x)
    disk, rim_edges, rim, neighbors = disk_at(facets, owners, incident, apex)
    red = set(facets[c])
    color = {v: int(v in red) for v in rim}
    mandatory = [e for e in set(owners) - set(rim_edges) if all(v in rim for v in e)]
    require(all(color[a] != color[b] for a, b in mandatory), "monochromatic rim chord")
    if x not in rim:
        require(
            sum(color.get(w) == 1 for w in neighbors[x]) <= 1,
            "exceptional vertex has too many red rim neighbors",
        )
        color[x] = 1
    for v in sorted(neighbors.keys() - color.keys()):
        color[v] = int(sum(color.get(w) == 1 for w in neighbors[v]) <= 1)
    result = assemble(apex, disk, rim_edges, color)
    return {**result, "exceptional_vertex": x, "apex_selection": reason}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    data = json.loads(parser.parse_args().input.read_text())
    print(
        json.dumps(
            one_high(data["facets"] if isinstance(data, dict) else data), indent=2
        )
    )
