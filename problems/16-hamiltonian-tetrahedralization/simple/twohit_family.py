"""Build a family with a dual Hamiltonian cycle and protected boundary patches."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "gluing"), str(HERE.parent / "hard-instance")]
from assemble import pulling_orders, read_pieces, splice
from family import cells_form_cycle, stack
from generate import mckay_sphere
from verify import verify_nonham


def restore(facets, cycle, face, tip):
    stack(cycle, face, tip)
    facets.remove(face)
    facets.update(face - {v} | {tip} for v in face)


def stack_chain(n):
    if n < 5:
        raise ValueError("at least five vertices required for the stack chain")

    # Seed with the first two tetrahedra of a stack chain, triangulated
    # instead around the edge joining the two tips of that bipyramid.
    rim = (0, 1, 2)
    edges = list(map(frozenset, combinations(rim, 2)))
    facets = {edge | {tip} for edge in edges for tip in (3, 4)}
    cycle = [edge | {3, 4} for edge in edges]
    front = (1, 2, 4)
    for tip in range(5, n):
        restore(facets, cycle, frozenset(front), tip)
        front = (*front[1:], tip)
    return facets, cycle


def protect_facets(n, facets, cycle):
    original_facets = sorted(tuple(sorted(face)) for face in facets)
    next_vertex = n
    seams = []
    for a, b, c in original_facets:
        x, y, z = range(next_vertex, next_vertex + 3)
        next_vertex += 3
        restore(facets, cycle, frozenset((a, b, c)), x)
        restore(facets, cycle, frozenset((b, c, x)), y)
        restore(facets, cycle, frozenset((c, x, y)), z)
        seams.append(frozenset((x, y, z)))

    data = json.loads((HERE.parent / "hard-instance" / "polytope.json").read_text())
    _, pieces = read_pieces(list(map(frozenset, data["facets"])))
    patch, cap = pieces[0]
    interior = sorted(frozenset.union(*patch) - cap)
    assert len(patch) == 38 and len(interior) == 18
    _, rotation = mckay_sphere()
    numbered = [cap, *(f for f in patch if f != cap)]
    assert all(
        {j for j, other in enumerate(numbered, start=1) if len(face & other) == 2}
        == set(neighbors)
        for face, neighbors in zip(numbered, rotation)
    )
    verify_nonham(rotation)

    options = {}
    for loop in pulling_orders(patch, True):
        (i,) = (i for i, t in enumerate(loop) if cap <= t)
        pair = frozenset((cap & loop[i - 1], cap & loop[(i + 1) % len(loop)]))
        options.setdefault(pair, loop)
    assert len(options) >= 2

    blocks = []
    for seam in seams:
        labels = dict(zip(sorted(cap), sorted(seam)))
        labels.update(zip(interior, range(next_vertex, next_vertex + len(interior))))
        next_vertex += len(interior)

        def mapped(face, labels=labels):
            return frozenset(labels[v] for v in face)

        block = tuple(mapped(f) for f in patch if f != cap)
        blocks.append(block)
        facets.remove(seam)
        facets.update(block)
        for loop in options.values():
            result = splice(cycle, list(map(mapped, loop)), seam, True)
            if result:
                cycle = result
                break
        else:
            raise ValueError("no compatible attachment cycle")

    assert len(blocks) == 2 * n - 4
    assert next_vertex == n + 21 * len(blocks)
    assert len(facets) == 2 * next_vertex - 4
    assert len(cycle) == 2 * n - 7 + 41 * len(blocks)
    assert cells_form_cycle(cycle)
    multiplicities = Counter(cell - {v} for cell in cycle for v in cell)
    assert set(multiplicities.values()) == {1, 2}
    assert {f for f, count in multiplicities.items() if count == 1} == facets

    # After deletion of the original vertices, every block is connected
    # and the surviving boundary edges never cross between blocks.
    block_ids = {}
    for i, (block, seam) in enumerate(zip(blocks, seams)):
        vertices = frozenset.union(*block)
        assert len(vertices) == 21 and vertices.isdisjoint(block_ids)
        block_ids.update(dict.fromkeys(vertices, i))
        reached = set(seam)
        while True:
            expanded = reached.union(*(f for f in block if f & reached))
            if expanded == reached:
                break
            reached = expanded
        assert reached == vertices
    assert len(block_ids) == next_vertex - n
    assert all(len({block_ids[v] for v in face if v >= n}) <= 1 for face in facets)
    return facets, cycle, blocks


def build(n):
    if n < 10:
        raise ValueError("at least ten original vertices required")
    return protect_facets(n, *stack_chain(n))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original_vertices", nargs="?", type=int, default=10)
    parser.add_argument(
        "--json",
        type=Path,
        help="export facets, ordered tetrahedra and boundary patches",
    )
    args = parser.parse_args()
    n = args.original_vertices
    facets, cycle, blocks = build(n)
    if args.json:
        args.json.write_text(
            json.dumps(
                {
                    "original_vertices": n,
                    "facets": sorted(sorted(f) for f in facets),
                    "cycle": [sorted(t) for t in cycle],
                    "blocks": [[sorted(f) for f in block] for block in blocks],
                }
            )
            + "\n"
        )
    print(
        f"{n + 21 * len(blocks)} vertices, {len(facets)} triangular facets, "
        f"{len(cycle)} tetrahedra in a dual Hamiltonian cycle, {len(blocks)} patches"
    )


if __name__ == "__main__":
    main()
