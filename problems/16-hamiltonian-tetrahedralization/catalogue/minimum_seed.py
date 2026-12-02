"""Enumerate bounded-edge clique covers and mod-two fillings of record 132."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

from seven_family import seed
from verify import check


def covers(facets, budget):
    size = 1 + max(max(f) for f in facets)
    edges = {e for f in facets for e in combinations(f, 2)}
    missing = {e: 1 << i for i,e in enumerate(
        e for e in combinations(range(size), 2) if e not in edges)}
    rows = []
    for f in facets:
        masks = [sum(missing.get(tuple(sorted((x,v))), 0) for v in f)
                 for x in range(size) if x not in f]
        if 0 not in masks:
            rows.append(tuple(masks))
    rows.sort(key=lambda row: sum(4**(3-m.bit_count()) for m in row))
    # Encode every (facet, apex) choice as a bit. Level d holds precisely
    # the choices having d missing spokes after the current edge additions.
    options = []
    row_bits = []
    by_edge = {bit: 0 for bit in missing.values()}
    levels = [0] * 4
    for row in rows:
        indices = 0
        for mask in row:
            choice = 1 << len(options)
            indices |= choice
            levels[mask.bit_count()] |= choice
            options.append(mask)
            rest = mask
            while rest:
                bit = rest & -rest
                by_edge[bit] |= choice
                rest ^= bit
        row_bits.append(indices)
    found = set()
    visited = set()

    def visit(chosen, levels):
        if chosen in visited:
            return
        visited.add(chosen)
        room = budget - chosen.bit_count()
        feasible = sum(levels[1:room+1])
        best, size = 0, len(options)+1
        for row in row_bits:
            if row & levels[0]:
                continue
            moves = row & feasible
            count = moves.bit_count()
            if count == 0:
                return
            if count < size:
                best, size = moves, count
        if not best:
            extras = [m for m in missing.values() if chosen & m == 0]
            for add in combinations(extras, room):
                found.add(chosen | sum(add))
        while best:
            choice = best & -best
            best ^= choice
            extra = options[choice.bit_length()-1] & ~chosen
            remaining = extra
            after = levels
            while remaining:
                edge = remaining & -remaining
                remaining ^= edge
                hit = by_edge[edge]
                a,b,c,d = after
                after = (a | (b & hit), (b & ~hit) | (c & hit),
                         (c & ~hit) | (d & hit), d & ~hit)
            visit(chosen | extra, after)

    visit(0, levels)
    return [tuple(e for e,m in missing.items() if m & chosen) for chosen in sorted(found)]


def fillings(facets, additions):
    """List every binary 3-chain with prescribed boundary over the allowed edges."""
    size = 1 + max(max(f) for f in facets)
    edges = set(additions) | {e for f in facets for e in combinations(f, 2)}
    adj = [set() for _ in range(size)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    tets = [(a,b,c,d) for a,b in sorted(edges) for c in sorted(adj[a] & adj[b])
            if c > b for d in sorted(adj[a] & adj[b] & adj[c]) if d > c]
    triangles = {f: 1 << i for i,f in enumerate(combinations(range(size), 3))}
    rhs = sum(triangles[f] for f in facets)
    basis = {}
    kernel = []
    def reduce(vector, chain):
        while vector and (pivot := vector.bit_length()) in basis:
            column, source = basis[pivot]
            vector ^= column
            chain ^= source
        return vector, chain
    for i,tet in enumerate(tets):
        faces = sum(triangles[f] for f in combinations(tet, 3))
        vector, chain = reduce(faces, 1 << i)
        if vector:
            basis[vector.bit_length()] = (vector, chain)
        else:
            kernel.append(chain)
    residue, particular = reduce(rhs, 0)
    if residue:
        return tets, []
    solutions = [particular]
    for relation in kernel:
        solutions += [s ^ relation for s in solutions]
    return tets, [tuple(t for i,t in enumerate(tets) if s >> i & 1) for s in solutions]


def dual_path(cells):
    cellsets = list(map(set, cells))
    neighbors = [sum(1 << j for j,t in enumerate(cellsets) if len(s & t) == 3)
                 for s in cellsets]
    @lru_cache(None)
    def extend(last, left):
        if not left:
            return (last,)
        moves = neighbors[last] & left
        while moves:
            bit = moves & -moves
            moves ^= bit
            tail = extend(bit.bit_length()-1, left ^ bit)
            if tail:
                return (last, *tail)
        return ()
    full = (1 << len(cells))-1
    return next((p for j in range(len(cells))
                 if (p := extend(j, full ^ (1 << j)))), ())


def examine(facets, budget):
    found = covers(facets, budget)
    print("budget", budget, "covers", len(found), flush=True)
    hull_edges = {e for f in facets for e in combinations(f, 2)}
    cone = {tuple(sorted((7,*f))) for f in facets if 7 not in f}
    used = set()
    filling_sets = 0
    all_chains = 0
    for additions in found:
        tets, solutions = fillings(facets, additions)
        if budget == 7:
            check(len(tets) == 27 and set(tets) == cone, "unexpected cone cliques")
        if solutions:
            filling_sets += 1
        all_chains += len(solutions)
        for cells in solutions:
            if len(cells) != 23-3+budget:
                continue
            interior = {e for t in cells for e in combinations(t, 2)} - hull_edges
            if interior == set(additions):
                used.add(cells)
    print("sets admitting a filling", filling_sets, "chains including repeats", all_chains,
          "distinct exact-budget cell candidates", len(used), flush=True)
    hams = []
    for cells in sorted(used):
        if path := dual_path(cells):
            hams.append((cells, path))
    print("Hamiltonian candidates", len(hams), flush=True)
    expected = {7: (1,1,1,1,0), 8: (254,254,287,104,4)}
    if budget in expected:
        check((len(found), filling_sets, all_chains, len(used), len(hams)) == expected[budget],
              "unexpected census")
    if budget == 7:
        check(all(7 in pair for pair in found[0]), "extra edge misses the cone apex")
        check(set(next(iter(used))) == cone, "unexpected minimum filling")
        print("unique extra-edge set", found[0])
        remaining = {j for j,f in enumerate(facets) if 7 not in f} - {12,23}
        pieces = []
        while remaining:
            component = [remaining.pop()]
            for j in component:
                neighbors = {k for k in remaining if len(set(facets[j]) & set(facets[k])) == 2}
                component.extend(neighbors)
                remaining -= neighbors
            pieces.append(sorted(component))
        check(len(pieces) == 4, "two-facet separator failed")
        print("components after deleting 12,23", sorted(pieces))
    for cells, path in hams:
        print("remove from cone", sorted(cone-set(cells)))
        print("add to cone", sorted(set(cells)-cone))
        print("cell path (indices in sorted cell list)", path)
    return used, hams


if __name__ == "__main__":
    facets = seed(Path(sys.argv[1]))
    for budget in map(int,sys.argv[2:]):
        examine(facets,budget)
