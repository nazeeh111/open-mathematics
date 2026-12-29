"""Check the regional inequalities with independent face floods.

For each request set use the smallest possible local label counts.
Compute deficits of the regions of L directly, without inserting sites
and edges into J. No matching or geometric coordinates are used.
"""

from collections import Counter, defaultdict
from itertools import product
from random import Random

from verify_separated import check_sphere, edges, tube


def components(nodes, adjacency):
    result = {}
    for start in nodes:
        if start in result:
            continue
        stack = [start]
        result[start] = start
        while stack:
            for w in adjacency[stack.pop()]:
                if w not in result:
                    result[w] = start
                    stack.append(w)
    return result


def regions(graph, faces, across):
    """Compute the host region of each triangle and its boundary data."""
    vertices = defaultdict(set)
    dual = defaultdict(set)
    for edge, (f, g) in across.items():
        if edge in graph:
            v, w = edge
            vertices[v].add(w)
            vertices[w].add(v)
        else:
            dual[f].add(g)
            dual[g].add(f)
    comp = components(vertices, vertices)
    region = components(range(len(faces)), dual)
    length = Counter()
    walks = defaultdict(set)
    for edge in graph:
        for f in across[edge]:  # A bridge counts twice even in the same region.
            w = region[f]
            length[w] += 1
            walks[w].add(comp[edge[0]])
    deficit = {w: length[w] + 3 * len(walks[w]) - 6 for w in length}
    assert min(deficit.values()) >= 0
    assert sum(deficit.values()) == 3 * len(vertices) - 6 - len(graph)
    return region, deficit, walks, set(vertices)


def check(faces, info, across, root_edges, marks, H, count):
    _, star, neighbors = info
    A = set(faces[0]).union(*(faces[f] for f in H))
    active = set(marks) & A
    C = set(faces[0]) | active
    for v in A - C:
        row = star[v]
        # One label is possible precisely for nonconsecutive faces
        # fewer in number than half the degree.
        if 2 * len(H.intersection(row)) >= len(row) or any(
            f in H and row[j - 1] in H for j, f in enumerate(row)
        ):
            C.add(v)
    J = root_edges | {e for e, (i, j) in across.items() if i in H and j in H}
    L = root_edges | {e for e, (i, j) in across.items() if i in H or j in H}
    W, beta, walks, boundary = regions(J, faces, across)
    sub, contributions, _, covered = regions(L, faces, across)
    assert covered == A and boundary <= C
    alpha = Counter()
    for f, weight in contributions.items():
        alpha[W[f]] += weight
    assert all(W[f] == W[sub[f]] for f in sub)
    isolated = C - boundary
    z = Counter(W[star[v][0]] for v in isolated)
    touching_root = {W[f] for e in root_edges for f in across[e]}
    demand = Counter()
    number = Counter()
    for b in active:
        f, g = marks[b]
        w = W[f]
        assert w == W[g]
        tips = set(faces[f]) ^ set(faces[g])
        assert len(tips) == 2
        cost = 2 if tips - C else 1
        if b in isolated and not neighbors[b] & C:
            cost = 3
        number[w] += 1
        demand[w] += cost
        count["local cost " + str(cost)] += 1
    for w in beta:
        D = alpha[w] + beta[w] + 3 * z[w]
        assert alpha[w] >= demand[w]
        assert D >= 6 * number[w]
        if w not in touching_root:
            assert D % 3 == 0
        if number[w]:
            count["marked regions"] += 1
            count["several walks"] += len(walks[w]) > 1
            count["several active marks"] += number[w] > 1
            count["meets a root edge"] += w in touching_root
            count["equality"] += D == 6 * number[w]
    assert len(H) <= len(A) + len(C) - 6 - 2 * len(active)
    count["request sets"] += 1


def run():
    faces = tube(9, width=10)
    owner, _, neighbors = info = check_sphere(faces)
    across = {(v, w): (f, owner[w, v]) for (v, w), f in owner.items() if v < w}
    root_edges = {tuple(sorted(e)) for e in edges(faces[0])}
    exceptional = (31, 36, 91)
    rng = Random(29)
    count = Counter()
    for spokes in product(*(sorted(neighbors[v]) for v in exceptional)):
        marks = {v: (owner[v, w], owner[w, v]) for v, w in zip(exceptional, spokes)}
        free = sorted(
            set(range(len(faces))) - {0, owner[0, 2]} - set().union(*marks.values())
        )
        # Include every remaining request, then vary the density. Random
        # masks are repeatable. Hits for each case are counted explicitly.
        for H in (
            set(free),
            *({f for f in free if rng.randrange(10) < d} for d in (2, 5, 7, 9)),
        ):
            check(faces, info, across, root_edges, marks, H, count)
    assert count["request sets"] == 1800
    assert (
        count["marked regions"],
        count["several walks"],
        count["several active marks"],
        count["equality"],
    ) == (3557, 964, 881, 1432)
    keys = [
        "local cost 1",
        "local cost 2",
        "local cost 3",
        "several walks",
        "several active marks",
        "meets a root edge",
        "equality",
    ]
    assert all(count[key] for key in keys)
    print(dict(count))


if __name__ == "__main__":
    run()
