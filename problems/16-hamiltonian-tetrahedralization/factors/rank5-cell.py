"""Check paths after pendant-ring replacements on all necessary rank-five cell kernels."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

rank_four = run_path(str(Path(__file__).with_name("rank4-cell.py")))
simple_cycles = rank_four["simple_cycles"]
has_path = rank_four["has_path"]


def normalized(edges):
    return tuple(sorted(tuple(sorted(e)) for e in edges))


@lru_cache(None)
def canonical(edges):
    n = max(v for e in edges for v in e) + 1
    matrix = [[0] * n for _ in range(n)]
    for u, v in edges:
        matrix[u][v] += 1
        matrix[v][u] += 1

    def refine(parts):
        while True:
            refined = []
            for cell in parts:
                groups = {}
                for v in cell:
                    key = (
                        matrix[v][v],
                        *(sum(matrix[v][w] for w in block) for block in parts),
                    )
                    groups.setdefault(key, []).append(v)
                refined.extend(groups[k] for k in sorted(groups))
            if len(refined) == len(parts):
                return refined
            parts = refined

    current = None
    mappings = []

    def descend(parts):
        nonlocal current, mappings
        parts = refine(parts)
        split = next((j for j, part in enumerate(parts) if len(part) > 1), None)
        if split is not None:
            cell = parts[split]
            for v in cell:
                descend(
                    parts[:split]
                    + [[v], [w for w in cell if w != v]]
                    + parts[split + 1 :]
                )
            return
        perm = [0] * n
        for j, (v,) in enumerate(parts):
            perm[v] = j
        image = normalized((perm[u], perm[v]) for u, v in edges)
        if current is None or image < current:
            current = image
            mappings = []
        if image == current:
            mappings.append(tuple(perm))

    descend([list(range(n))])
    return current, mappings


def cubic_graphs(rank):
    current = {((0, 1),) * 3, ((0, 0), (0, 1), (1, 1))}
    for oldrank in range(2, rank):
        nextgraphs = set()
        u, v = 2 * oldrank - 2, 2 * oldrank - 1
        for graph in current:
            for i, (a, b) in enumerate(graph):
                remaining = list(graph[:i] + graph[i + 1 :])
                cases = [
                    remaining + [(a, u), (u, b), (u, v), (v, v)],
                    remaining + [(a, u), (u, v), (u, v), (v, b)],
                ]
                for j in range(i + 1, len(graph)):
                    c, d = graph[j]
                    cases.append(
                        list(graph[:i] + graph[i + 1 : j] + graph[j + 1 :])
                        + [(a, u), (u, b), (c, v), (v, d), (u, v)]
                    )
                for edges in cases:
                    nextgraphs.add(canonical(normalized(edges))[0])
        current = nextgraphs
    return sorted(current)


def cores(rank):
    result = set()
    for graph in cubic_graphs(rank):
        n = 2 * rank - 2
        simple = sorted({e for e in graph if e[0] != e[1]})
        for k in range(n // 2 + 1):
            for matching in combinations(simple, k):
                if len({v for e in matching for v in e}) != 2 * k:
                    continue
                labels = list(range(n))
                remaining = list(graph)
                for a, b in matching:
                    labels[b] = a
                    remaining.remove((a, b))
                rename = {v: i for i, v in enumerate(sorted(set(labels)))}
                image = normalized(
                    (rename[labels[a]], rename[labels[b]]) for a, b in remaining
                )
                result.add(canonical(image)[0])
    return sorted(result)


def bases(edges, rank):
    """Yield independent edge-covering cycle bases with the necessary pairwise intersections."""
    for family in combinations(simple_cycles(edges), rank):
        span = {0}
        union = 0
        for m, _ in family:
            if m in span:
                break
            span.update({m ^ old for old in span})
            union |= m
        if len(span) != 1 << rank or union != (1 << len(edges)) - 1:
            continue
        forced_direct = 0
        for (a, nodes_a), (b, nodes_b) in combinations(family, 2):
            overlap = a & b
            common_nodes = (nodes_a & nodes_b).bit_count()
            if not overlap and common_nodes <= 1:
                continue
            if overlap.bit_count() == 1 and common_nodes == 2:
                forced_direct |= overlap
                continue
            break
        else:
            yield family, forced_direct


def marked_kernels(edges, automorphisms, rank):
    """The third field is one on a link with a nonempty run of degree-two cells."""
    seen = set()
    for family, forced_direct in bases(edges, rank):
        free = ((1 << len(edges)) - 1) ^ forced_direct
        runs = free
        while True:
            direct = [e for i, e in enumerate(edges) if not (runs >> i & 1)]
            if (
                all(a != b for a, b in direct)
                and len(set(direct)) == len(direct)
                and all(m & runs or m.bit_count() >= 3 for m, _ in family)
            ):
                key = min(
                    tuple(
                        sorted(
                            (*sorted((p[a], p[b])), (runs >> i) & 1)
                            for i, (a, b) in enumerate(edges)
                        )
                    )
                    for p in automorphisms
                )
                if key not in seen:
                    seen.add(key)
                    yield key
            if not runs:
                break
            runs = (runs - 1) & free


def loops_needed(n, kernel):
    loops = [i for i, (a, b, _) in enumerate(kernel) if a == b]
    for count in range(len(loops) + 1):
        for omit in combinations(loops, count):
            if has_path(n, [e for i, e in enumerate(kernel) if i not in omit]):
                return count
    return -1


def solve(rank):
    counts = Counter()
    for edges in cores(rank):
        _, perms = canonical(edges)
        n = 1 + max(v for edge in edges for v in edge)
        for kernel in marked_kernels(edges, perms, rank):
            need = loops_needed(n, kernel)
            counts[n, need] += 1
            if need == -1:
                print("failure", n, kernel, flush=True)
    return counts


if __name__ == "__main__":
    import sys

    rank = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    print("rank", rank, "statistics (branch count, least pendant removals)", flush=True)
    print(solve(rank), flush=True)
