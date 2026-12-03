"""Check paths after pendant-ring replacements on all necessary rank-four cell kernels."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


def multigraphs(degrees):
    """Loop/multiplicity adjacency matrices, one row after another."""
    pairs = [(i, j) for i in range(len(degrees)) for j in range(i, len(degrees))]
    remaining = list(degrees)
    edges = []

    def choose(k):
        if k == len(pairs):
            if not any(remaining):
                yield tuple(edges)
            return
        u, v = pairs[k]
        limit = remaining[u] // 2 if u == v else min(remaining[u], remaining[v])
        for count in range(limit + 1):
            if v == len(degrees) - 1 and remaining[u] != count * (1 + (u == v)):
                continue
            remaining[u] -= count
            remaining[v] -= count
            edges.extend([(u, v)] * count)
            yield from choose(k + 1)
            if count:
                del edges[-count:]
            remaining[u] += count
            remaining[v] += count

    yield from choose(0)


def connected(edges):
    adjacency = {}
    for a, b in edges:
        adjacency.setdefault(a, set()).add(b)
        adjacency.setdefault(b, set()).add(a)
    if not adjacency:
        return False
    seen = {next(iter(adjacency))}
    queue = list(seen)
    for a in queue:
        for b in adjacency[a] - seen:
            seen.add(b)
            queue.append(b)
    return len(seen) == len(adjacency)


def simple_cycles(edges):
    """A loop and a pair of parallel links can each represent a whole axis circle."""
    result = []
    for mask in range(1, 1 << len(edges)):
        selected = [e for i, e in enumerate(edges) if mask >> i & 1]
        degree = Counter(v for edge in selected for v in edge)
        if all(x == 2 for x in degree.values()) and connected(selected):
            result.append((mask, sum(1 << i for i in degree)))
    return result


def bases(edges):
    """Yield independent edge-covering four-tuples with the necessary pairwise intersections."""
    for family in combinations(simple_cycles(edges), 4):
        span = {0}
        union = 0
        for m, _ in family:
            if m in span:
                break
            span.update({m ^ old for old in span})
            union |= m
        if len(span) != 16 or union != (1 << len(edges)) - 1:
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


def relabeled(edges, perm):
    return tuple(sorted(tuple(sorted((perm[a], perm[b]))) for a, b in edges))


def marked_kernels(edges, automorphisms):
    """The third field is one on a link with a nonempty run of degree-two cells."""
    seen = set()
    for family, forced_direct in bases(edges):
        free = ((1 << len(edges)) - 1) ^ forced_direct
        runs = free
        while True:
            direct = [e for i, e in enumerate(edges) if not (runs >> i & 1)]
            if (all(a != b for a, b in direct) and len(set(direct)) == len(direct)
                    and all(m & runs or m.bit_count() >= 3 for m, _ in family)):
                key = min(tuple(sorted((*sorted((p[a], p[b])), (runs >> i) & 1)
                                       for i, (a, b) in enumerate(edges)))
                          for p in automorphisms)
                if key not in seen:
                    seen.add(key)
                    yield key
            if not runs:
                break
            runs = (runs - 1) & free


def has_path(n, kernel):
    adjacency = [set() for _ in range(n + sum(r for _, _, r in kernel))]
    fresh = n

    def link(a, b):
        adjacency[a].add(b)
        adjacency[b].add(a)

    for a, b, run in kernel:
        if run:
            link(a, fresh)
            link(b, fresh)
            fresh += 1
        else:
            link(a, b)

    @lru_cache(None)
    def extend(tip, left):
        return not left or any(extend(v, left ^ (1 << v))
                               for v in adjacency[tip] if left >> v & 1)

    return any(extend(v, ((1 << fresh) - 1) ^ (1 << v)) for v in range(fresh))


def loops_needed(n, kernel):
    loops = [i for i, (a, b, _) in enumerate(kernel) if a == b]
    for count in range(len(loops) + 1):
        for omit in combinations(loops, count):
            if has_path(n, [e for i, e in enumerate(kernel) if i not in omit]):
                return count
    raise ValueError(f"No path even with pendant rings available: {kernel}")


def solve():
    for four in range(4):
        three = 6 - 2 * four
        degrees = [3] * three + [4] * four
        n = len(degrees)
        perms = [p for p in permutations(range(n))
                 if all(degrees[i] == degrees[p[i]] for i in range(n))]
        seen = set()
        counts = Counter()
        for edges in multigraphs(degrees):
            if edges in seen:
                continue
            automorphisms = []
            for p in perms:
                image = relabeled(edges, p)
                seen.add(image)
                if image == edges:
                    automorphisms.append(p)
            if not connected(edges):
                continue
            for kernel in marked_kernels(edges, automorphisms):
                counts[loops_needed(n, kernel)] += 1
        yield three, four, counts


if __name__ == '__main__':
    print('degree-3  degree-4  kernels  already-path  one-ring  two-rings')
    for three, four, counts in solve():
        if set(counts) - {0, 1, 2}:
            raise ValueError(counts)
        print(three, four, sum(counts.values()), *(counts[k] for k in range(3)))
