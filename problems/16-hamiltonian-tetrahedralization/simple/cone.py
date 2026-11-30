"""Construct a Hamiltonian single-apex tetrahedralization from cyclic facet lists."""

import json
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, pairwise
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def edge(u, v):
    return (min(u, v), max(u, v))


def perimeter(polygon):
    return [edge(u, v) for u, v in zip(polygon, polygon[1:] + polygon[:1])]


def select_apex(owners, incident, contact):
    dual = defaultdict(set)
    for a, b in owners.values():
        dual[a].add(b)
        dual[b].add(a)

    for (u, _), (a, b) in owners.items():
        if (contact is None or contact in (a, b)) and len(dual[a] & dual[b]) == 2:
            (c,) = incident[u] - {a, b}
            return u, c
    raise ValueError("the facet dual has no edge with exactly two common neighbors")


def color_disk(neighbors, rim, red):
    color = {v: int(v in red) for v in rim}
    for v in sorted(neighbors.keys() - color.keys()):
        red = sum(color.get(u) == 1 for u in neighbors[v])
        color[v] = int(red <= 1)
    return color


def components(matchings):
    adjacency = defaultdict(set)
    for matching in matchings:
        for left, right in matching:
            adjacency[left].add(right)
            adjacency[right].add(left)
    component = {}
    for root in adjacency:
        if root in component:
            continue
        component[root] = root
        pending = [root]
        while pending:
            for vertex in adjacency[pending.pop()]:
                if vertex not in component:
                    component[vertex] = root
                    pending.append(vertex)
    return component


def crosses(first, second, positions):
    a, b = sorted(positions[port] for port in first)
    c, d = (positions[port] for port in second)
    return (a < c < b) != (a < d < b)


def merge_at_face(matching, ports, component):
    positions = {port: i for i, port in enumerate(ports)}
    for i, j in combinations(range(len(matching)), 2):
        a, b = matching[i]
        c, d = matching[j]
        if component[a] == component[c]:
            continue
        remaining = [pair for k, pair in enumerate(matching) if k not in (i, j)]
        for first, second in [((a, c), (b, d)), ((a, d), (b, c))]:
            if not crosses(first, second, positions) and all(
                not crosses(pair, old, positions)
                for pair in (first, second)
                for old in remaining
            ):
                matching[i], matching[j] = first, second
                return True
    return False


def single_circuit(port_lists):
    matchings = [list(zip(ports[::2], ports[1::2])) for ports in port_lists]
    while True:
        component = components(matchings)
        if len(set(component.values())) == 1:
            return matchings
        require(
            any(
                merge_at_face(matching, ports, component)
                for matching, ports in zip(matchings, port_lists)
            ),
            "the bichromatic dual admits no circuit merge",
        )


def triangulate(polygon, matching, color):
    """Realize a noncrossing matching by removing one monochromatic run at a time."""
    mates = {port: mate for a, b in matching for port, mate in [(a, b), (b, a)]}
    triangles = []
    while len(mates) > 2:
        boundary = perimeter(polygon)
        cuts = [i for i, port in enumerate(boundary) if port in mates]
        for i, j in zip(cuts, cuts[1:] + cuts[:1]):
            if mates[boundary[i]] == boundary[j]:
                break
        else:
            raise ValueError("the port matching has no consecutive pair")
        polygon = polygon[i:] + polygon[:i]
        run_length = (j - i) % len(polygon)
        triangles.extend(
            (polygon[0], a, b) for a, b in pairwise(polygon[1 : run_length + 2])
        )
        polygon = polygon[:1] + polygon[run_length + 1 :]
        del mates[boundary[i]]
        del mates[boundary[j]]

    # The remaining two monochromatic runs are split by the diagonal joining
    # their first vertices. A fan on each side keeps all triangles mixed.
    start = next(i for i, port in enumerate(perimeter(polygon)) if port in mates) + 1
    polygon = polygon[start:] + polygon[:start]
    split = next(i for i, v in enumerate(polygon) if color[v] != color[polygon[0]])
    first, second = polygon[:split], polygon[split:]
    triangles.extend((second[0], a, b) for a, b in pairwise(first))
    triangles.extend((first[0], a, b) for a, b in pairwise(second))
    return triangles


def order_triangles(triangles, rim_ports, color):
    owners = defaultdict(list)
    for i, triangle in enumerate(triangles):
        ports = [
            port for port in perimeter(triangle) if color[port[0]] != color[port[1]]
        ]
        require(len(ports) == 2, "a triangle is monochromatic")
        for port in ports:
            owners[port].append(i)
    require(
        all(
            len(ids) == (1 if port in rim_ports else 2) for port, ids in owners.items()
        ),
        "unexpected number of triangles incident to a bichromatic edge",
    )

    adjacency = [[] for _ in triangles]
    for ids in owners.values():
        if len(ids) == 2:
            a, b = ids
            adjacency[a].append(b)
            adjacency[b].append(a)

    (current,) = owners[rim_ports[0]]
    previous = None
    order = []
    for _ in triangles:
        order.append(current)
        onwards = [i for i in adjacency[current] if i != previous]
        if not onwards:
            break
        previous, current = current, onwards[0]
    require(
        len(set(order)) == len(triangles), "the triangle path misses some triangles"
    )
    require(order[-1] in owners[rim_ports[1]], "the path has the wrong final rim port")
    return [triangles[i] for i in order]


def color_rim(rim_edges, sides):
    """Find two boundary transitions separating the ends of every mandatory chord."""
    ring = defaultdict(list)
    for a, b in rim_edges:
        ring[a].append(b)
        ring[b].append(a)
    require(
        all(len(adj) == 2 for adj in ring.values()), "expected a disk boundary cycle"
    )
    order = [min(ring)]
    while len(order) < len(ring):
        nxt = next(x for x in ring[order[-1]] if x not in order[-2:])
        require(nxt not in order, "disconnected disk boundary")
        order.append(nxt)
    chords = [p for p in set(sides) - set(rim_edges) if all(v in ring for v in p)]
    for start, stop in combinations(range(len(order)), 2):
        red = set(order[start:stop])
        if all((a in red) != (b in red) for a, b in chords):
            return red
    return None


def incidence(facets):
    owners = defaultdict(list)
    incident = defaultdict(set)
    for i, facet in enumerate(facets):
        require(
            len(facet) >= 3 and len(set(facet)) == len(facet), "invalid facet cycle"
        )
        for vertex in facet:
            incident[vertex].add(i)
        for side in perimeter(facet):
            owners[side].append(i)
    require(
        all(len(ids) == 2 for ids in owners.values()),
        "expected two facets at every edge",
    )

    return owners, incident


def disk_at(facets, owners, incident, apex):
    disk = [facet for facet in facets if apex not in facet]
    rim_edges = [
        side for side, ids in owners.items() if len(set(ids) & incident[apex]) == 1
    ]
    rim = {vertex for side in rim_edges for vertex in side}
    neighbors = defaultdict(set)
    for u, v in owners:
        if apex not in (u, v):
            neighbors[u].add(v)
            neighbors[v].add(u)
    return disk, rim_edges, rim, neighbors


def assemble(apex, disk, rim_edges, color):
    rim_ports = [side for side in rim_edges if color[side[0]] != color[side[1]]]
    require(len(rim_ports) == 2, "expected exactly two bichromatic rim edges")

    port_lists = [
        [side for side in perimeter(facet) if color[side[0]] != color[side[1]]]
        for facet in disk
    ]
    require(
        all(ports and len(ports) % 2 == 0 for ports in port_lists),
        "invalid facet ports",
    )
    matchings = single_circuit(port_lists + [rim_ports])
    triangles = [
        triangle
        for polygon, matching in zip(disk, matchings[:-1])
        for triangle in triangulate(polygon, matching, color)
    ]
    require(
        len(triangles) == sum(len(polygon) - 2 for polygon in disk),
        "wrong triangle count",
    )
    return {
        "apex": apex,
        "tetrahedra": [
            (apex, *triangle)
            for triangle in order_triangles(triangles, rim_ports, color)
        ],
    }


def construct(facets, apex=None, contact=None):
    """Return an apex and an ordered tetrahedralization for a simple polytope."""
    owners, incident = incidence(facets)
    require(
        incident and all(len(ids) == 3 for ids in incident.values()),
        "expected a simple 3-polytope",
    )
    require(
        contact is None or (apex is None and 0 <= contact < len(facets)),
        "contact requires a valid facet index and a free apex",
    )
    if apex is None:
        apex, c = select_apex(owners, incident, contact)
        red = set(facets[c])
    else:
        require(apex in incident, "unknown apex")
        red = None
    disk, rim_edges, rim, neighbors = disk_at(facets, owners, incident, apex)
    if red is None:
        red = color_rim(rim_edges, owners)
        if red is None:
            return None
    color = color_disk(neighbors, rim, red)
    return assemble(apex, disk, rim_edges, color)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument(
        "input", type=Path, help="JSON object with cyclic facets of integer vertex IDs"
    )
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--apex", type=int, help="test a specified apex")
    group.add_argument(
        "--contact-facet", type=int, help="choose an endpoint facet by zero-based index"
    )
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    facets = data["facets"] if isinstance(data, dict) else data
    print(json.dumps(construct(facets, args.apex, args.contact_facet), indent=2))


if __name__ == "__main__":
    main()
