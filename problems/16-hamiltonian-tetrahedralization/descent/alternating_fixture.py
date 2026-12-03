"""Check a five-level alternating cactus on exact rational coordinates."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, pairwise
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "factors"))
from cactus_fixture import Extension, mean, oracle, signs_oracle, validate_facets, verify


@dataclass
class Ring:
    poles: tuple
    rim: tuple
    children: tuple


def realization():
    # Every nonroot tuple lists the private sectors of an edge ring. Its
    # closing sector is the tetrahedron shared with its parent ring.
    triangle = (None, None)
    deep_double = (triangle, None, None)
    private_fan = (deep_double, triangle, (None, None, None))
    tree = ((private_fan, None), (None, None, None, None), triangle, triangle)
    points = [(0,0,3), (0,0,-3), (2,0,0), (0,2,0), (-2,0,0), (0,-2,0)]
    points = [tuple(map(Fraction, point)) for point in points]
    rim = (2,3,4,5)
    sides = list(pairwise(rim + rim[:1]))
    boundary = [(pole,a,b) for pole in (0,1) for a,b in sides]
    state = Extension(points, boundary, Fraction(1,128))
    original = {frozenset((0,1,a,b)) for a,b in sides}

    def grow(spec, p, q, x, y):
        if spec is None:
            return None
        assert len(spec) >= 2
        z = state.insert(mean([state.points[x], state.points[y]]), [(p,x,y), (q,x,y)])
        original.update((frozenset((x,y,p,z)), frozenset((x,y,z,q))))
        chain = [p,z]
        for _ in spec[2:]:
            w = state.insert(mean([state.points[z], state.points[q]]), [(x,z,q), (y,z,q)])
            original.remove(frozenset((x,y,z,q)))
            original.update((frozenset((x,y,z,w)), frozenset((x,y,w,q))))
            z = w
            chain.append(z)
        chain.append(q)
        children = tuple(grow(sub, x, y, a, b) for sub,(a,b) in zip(spec,pairwise(chain)))
        return Ring((x,y), tuple(chain), children)

    children = tuple(grow(sub, 0, 1, a, b) for sub,(a,b) in zip(tree,sides))
    return state, Ring((0,1), rim, children), original


def alternating(ring, root=False):
    """Walk the retained fan, replacing occupied sectors by two-layer excursions."""
    p,q = ring.poles
    chain = ring.rim + ring.rim[:1] if root else ring.rim
    cells = []
    for (a,b), child in zip(pairwise(chain), ring.children):
        if child is None:
            cells.append(frozenset((p,q,a,b)))
            continue
        assert child.poles == (a,b) and (child.rim[0],child.rim[-1]) == (p,q)
        # Fan the rim polygon from p. In reverse fan order the first triangle
        # contains the incoming qp and the last the outgoing p--rim[1].
        strip = [(p,u,v) for u,v in reversed(list(pairwise(child.rim[1:])))]
        cells.extend(frozenset((a,*t)) for t in strip)
        assert all(s is None for s in child.children[1:])
        grandchild = child.children[0]
        if grandchild is not None:
            assert grandchild.poles == (p,child.rim[1])
            assert (grandchild.rim[0],grandchild.rim[-1]) == (a,b)
            cells.extend(alternating(grandchild))
        cells.extend(frozenset((b,*t)) for t in reversed(strip))
    return cells


def main():
    state, root, original = realization()
    validate_facets(state.points, list(state.facets.values()), state.planes)
    denominator = lcm(*(x.denominator for p in state.points for x in p))
    points = [tuple(int(x*denominator) for x in p) for p in state.points]
    facets = set(state.facets)
    original_faces = Counter(f for t in original for f in combinations(sorted(t),3))
    assert {f for f,n in original_faces.items() if n == 1} == facets
    assert set(original_faces.values()) == {1,2}
    hull_edges = {e for f in facets for e in combinations(f,2)}
    all_edges = {e for t in original for e in combinations(sorted(t),2)}
    interior = all_edges - hull_edges
    # The input dual is bridgeless, with each interior face on exactly one
    # axis cycle. The ring labels account for all the interior edges.
    assert all(sum(e in interior for e in combinations(f,2)) == 1
               for f,n in original_faces.items() if n == 2)

    def rings(node, level=0):
        yield level, node
        for child in node.children:
            if child is not None:
                yield from rings(child, level+1)

    nodes = list(rings(root))
    assert {tuple(sorted(n.poles)) for _,n in nodes} == interior
    assert max(level for level,_ in nodes) == 4
    assert any(level > 0 and level % 2 == 0 and len(n.rim) % 2 == 0 and
               1 + sum(c is not None for c in n.children) > 2 for level,n in nodes)
    assert any(level % 2 == 1 and len(n.rim) == 3 and n.children[0] is not None
               for level,n in nodes)

    cycle = alternating(root, root=True)
    checked = verify(points, list(state.facets.values()), list(map(sorted,cycle)), cycle=True)
    expected = sum(len(n.rim) - int(level != 0) for level,n in nodes if level % 2 == 0)
    expected += sum(2*(len(n.rim)-2)-1 for level,n in nodes if level % 2 == 1)
    assert len(cycle) == expected
    # The original mesh has its own volume and intersection checks, without
    # imposing a Hamiltonian order on its tetrahedra.
    determinants = {t: oracle["orient"](*(points[i] for i in t))
                    for t in combinations(range(len(points)),4)}
    ordered = sorted(tuple(sorted(t)) for t in original)
    assert all(determinants[t] for t in ordered)
    assert sum(abs(determinants[t]) for t in ordered) == checked["six_times_volume"]
    signs = {t: (v > 0) - (v < 0) for t,v in determinants.items()}
    circuits = signs_oracle["signed_circuits"](len(points), signs)
    assert not any(signs_oracle["incompatible_cells"](ordered, circuits))

    volume = Fraction(checked["six_times_volume"], 6*denominator**3)
    print(f"{len(nodes)} rings, {max(level for level,_ in nodes)+1} levels, "
          f"{len(original)} original cells, {len(cycle)} cells in the cycle")
    print(f'{len(points)} vertices, {len(facets)} boundary triangles, volume {volume}, '
          f'{checked["pairwise_intersections"]} tetrahedron pairs checked')


if __name__ == "__main__":
    main()
