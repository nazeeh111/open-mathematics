"""Reconstruct finite marked dual candidates with two sectors on each nonempty run."""

import ast
import sys
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

lib = run_path(str(Path(__file__).with_name("rank5-cell.py")))


def root(parent, vertex):
    while parent[vertex] != vertex:
        vertex = parent[vertex]
    return vertex


def merge(parent, a, b):
    a, b = root(parent, a), root(parent, b)
    parent[max(a, b)] = min(a, b)


def mesh_models(kernel, family):
    n = 1 + max(max(a, b) for a, b, _ in kernel)
    rank = len(family)
    # Four local slots per branch. Slot j is opposite the jth incident dual half-edge.
    contacts = [[] for _ in range(n)]
    local_slot = {}
    for j, (a, b, _) in enumerate(kernel):
        for k, v in enumerate((a, b)):
            port = (j, k)
            local_slot[port] = 4 * v + len(contacts[v])
            contacts[v].append(port)
    seen_axes = set()
    params = []
    for v, row in enumerate(contacts):
        for h, (circle, _) in enumerate(family):
            incident = {local_slot[p] for p in row if circle >> p[0] & 1}
            if not incident:
                continue
            assert len(incident) == 2
            a, b = sorted(set(range(4 * v, 4 * v + 4)) - incident)
            params.append((h, a, b, h in seen_axes))
            seen_axes.add(h)
    sides = [[] for _ in kernel]
    for j, (u, v, _) in enumerate(kernel):
        h = next(h for h, (c, _) in enumerate(family) if c >> j & 1)
        for k, b in enumerate((u, v)):
            row = contacts[b]
            two = [local_slot[p] for p in row if family[h][0] >> p[0] & 1]
            (third,) = set(two) - {local_slot[j, k]}
            sides[j].append(third)
        sides[j].append(h)
    produced = set()
    mask_count = sum(p[3] for p in params)
    for sign in range(1 << mask_count):
        parent = list(range(4 * n + 2 * rank))

        remaining = sign
        for h, a, b, free in params:
            if free:
                if remaining & 1:
                    a, b = b, a
                remaining >>= 1
            merge(parent, a, 4 * n + 2 * h)
            merge(parent, b, 4 * n + 2 * h + 1)
        for j, (u, v, marked) in enumerate(kernel):
            if not marked:
                merge(parent, sides[j][0], sides[j][1])
        cells = [
            tuple(sorted(root(parent, 4 * b + i) for i in range(4))) for b in range(n)
        ]
        axes = [
            tuple(
                sorted((root(parent, 4 * n + 2 * h), root(parent, 4 * n + 2 * h + 1)))
            )
            for h in range(rank)
        ]
        if (
            any(len(set(c)) != 4 for c in cells)
            or len(set(axes)) != rank
            or any(a == b for a, b in axes)
        ):
            continue
        expected = set()
        for j, (u, v, marked) in enumerate(kernel):
            if not marked:
                expected.add(tuple(sorted((u, v))))
                continue
            x, y, h = sides[j]
            p, q = axes[h]
            mid = len(parent) + j
            a, b = len(cells), len(cells) + 1
            cells.extend(
                [
                    tuple(sorted((p, q, root(parent, x), mid))),
                    tuple(sorted((p, q, mid, root(parent, y)))),
                ]
            )
            expected.update([tuple(sorted((u, a))), (a, b), tuple(sorted((v, b)))])
        if any(len(set(c)) != 4 for c in cells) or len(set(cells)) != len(cells):
            continue
        owners = defaultdict(list)
        for j, c in enumerate(cells):
            for t in combinations(c, 3):
                owners[t].append(j)
        if any(len(row) > 2 for row in owners.values()):
            continue
        if expected != {tuple(row) for row in owners.values() if len(row) == 2}:
            continue
        # The ball count and boundary incidence are necessary even for abstract representatives.
        vertices = {v for c in cells for v in c}
        if len(vertices) != len(cells) + 3 - rank:
            continue
        boundary = [t for t, row in owners.items() if len(row) == 1]
        sides_count = Counter(e for t in boundary for e in combinations(t, 2))
        if set(sides_count.values()) != {2}:
            continue
        all_edges = {e for c in cells for e in combinations(c, 2)}
        if all_edges - set(sides_count) != set(axes):
            continue
        # Identical labeled tetrahedron lists require only one test.
        signature = tuple(cells)
        if signature not in produced:
            produced.add(signature)
            yield tuple(cells), tuple(axes), tuple(boundary)


def residual_bases(log):
    lines = [
        line
        for line in Path(log).read_text().splitlines()
        if line.startswith("failure")
    ]
    if len(lines) != 31:
        raise ValueError("expected 31 residual rank-five graphs")
    for i, line in enumerate(lines, 1):
        _, _, text = line.split(" ", 2)
        kernel = ast.literal_eval(text)
        edges = [(a, b) for a, b, _ in kernel]
        runs = sum(r << j for j, (_, _, r) in enumerate(kernel))
        admissible = [
            fam
            for fam, forced in lib["bases"](edges, 5)
            if not runs & forced and all(m & runs or m.bit_count() >= 3 for m, _ in fam)
        ]
        if len(admissible) != 1:
            raise ValueError(f"kernel {i} has {len(admissible)} bases")
        family = admissible[0]
        if any(not m & runs and m.bit_count() == 3 for m, _ in family):
            route = "three-to-two"
        elif sum(m.bit_count() for m, _ in family) == len(edges):
            route = "cactus"
        else:
            route = "core"
        yield i, kernel, family, route


def concrete_cores(log):
    for i, kernel, family, route in residual_bases(log):
        if route == "core":
            yield i, kernel, family


if __name__ == "__main__":
    for i, k, fam, route in residual_bases(sys.argv[1]):
        count = sum(1 for _ in mesh_models(k, fam)) if route == "core" else 0
        print(i, route, count, flush=True)
