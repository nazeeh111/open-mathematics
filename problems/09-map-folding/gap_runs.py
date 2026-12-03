"""Exact three-row recognition by merging runs of consecutive strip cells."""

import argparse
from collections import defaultdict
from itertools import combinations, product

from closure import maekawa, problem
from cut_merge import check_order
from gap_interleave import interleave
from longitudinal_code import valid_order
from strip_join import hinges


def shuffles(a, c):
    for positions in combinations(range(len(a) + len(c)), len(a)):
        left = set(positions)
        i, j = iter(a), iter(c)
        yield tuple(next(i) if t in left else next(j) for t in range(len(a) + len(c)))


def eliminate(domains, relations):
    """Width-two variable elimination. Record the choices for backtracking."""
    vertices = set(range(len(domains)))
    neighbors = {g: set() for g in vertices}
    for g,h in relations:
        neighbors[g].add(h)
        neighbors[h].add(g)

    def allowed(g, x, h, y):
        return ((x,y) in relations[g,h] if g < h else (y,x) in relations[h,g])

    history = []
    while vertices:
        g = min(vertices, key=lambda v: len(neighbors[v]))
        adj = sorted(neighbors[g])
        if len(adj) > 2:
            raise AssertionError("the projected bridge graph must have treewidth at most two")
        choices = {}
        for assignment in product(*(domains[h] for h in adj)):
            for x in domains[g]:
                if all(allowed(g,x,h,y) for h,y in zip(adj,assignment)):
                    choices[assignment] = x
                    break
        if not choices:
            return None
        if len(adj) == 2:
            h,j = adj
            if (h,j) in relations:
                relations[h,j].intersection_update(choices)
            else:
                relations[h,j] = set(choices)
                neighbors[h].add(j)
                neighbors[j].add(h)
        elif adj:
            h, = adj
            domains[h] = [y for y in domains[h] if (y,) in choices]
        for h in adj:
            neighbors[h].remove(g)
            del relations[min(g,h),max(g,h)]
        vertices.remove(g)
        history.append((g,adj,choices))

    result = {}
    for g,adj,choices in reversed(history):
        result[g] = choices[tuple(result[h] for h in adj)]
    return result


def merge(n, upper, lower):
    """Merge prescribed valid strip orders; cell IDs use the original three-row grid."""
    edges = list(hinges(3,n))
    check_order(upper,range(2*n),edges)
    check_order(lower,range(n,3*n),edges)
    middle = tuple(v for v in upper if v >= n)
    if middle != tuple(v for v in lower if v < 2*n):
        return None

    gap = {}
    rows = [[[] for _ in range(n+1)] for _ in range(2)]
    marks = set()
    incident = [[] for _ in range(n+1)]
    specials = [[], []]
    for r, order in enumerate((upper,lower)):
        g = 0
        rank = {v:i for i,v in enumerate(order)}
        for v in order:
            if n <= v < 2*n:
                g += 1
            else:
                gap[v] = g
                rows[r][g].append(v)
        for j in range(n-1):
            v = 2*n*r + j
            if abs(rank[v] - rank[v+1]) == 1:
                continue
            a,b = sorted((v,v+1),key=rank.__getitem__)
            hinge = a,b,j%2
            specials[r].append(hinge)
            marks.update((a,b))
            for g in {gap[a],gap[b]}:
                incident[g].append(hinge)

    unary = [[] for _ in range(n+1)]
    links = defaultdict(list)
    for a,b,p in specials[0]:
        for c,d,q in specials[1]:
            if p != q:
                continue
            fixed = 0
            terms = defaultdict(list)
            for u,v,w in ((a,c,1),(b,c,-1),(a,d,-1),(b,d,1)):
                if gap[u] == gap[v]:
                    terms[gap[u]].append((u,v,w))
                elif gap[u] < gap[v]:
                    fixed += w
            if not terms:
                if fixed:
                    return None
            elif len(terms) == 1:
                g, = terms
                unary[g].append((fixed,terms[g]))
            else:
                g,h = sorted(terms)
                # Both bridges start in g and end in h; nesting reverses
                # the relative order of the two rows' endpoints.
                links[g,h].append(((a,c),(b,d)))

    states = []
    positions = []
    for g in range(n+1):
        orders = []
        ranks = []
        marked_a, marked_c = ([v for v in row[g] if v in marks] for row in rows)
        for word in shuffles(marked_a,marked_c):
            pos = {v:i for i,v in enumerate(word)}
            if any(fixed + sum(w*(pos[u]<pos[v]) for u,v,w in terms)
                   for fixed,terms in unary[g]):
                continue
            local = interleave(rows[0][g],rows[1][g],incident[g],word)
            if local is not None:
                orders.append(local)
                ranks.append(pos)
        if not orders:
            return None
        states.append(orders)
        positions.append(ranks)
    domains = [list(range(len(options))) for options in states]
    relations = {}
    for (g,h), tests in links.items():
        relations[g,h] = {
            (i,j) for i in domains[g] for j in domains[h]
            if all((positions[g][i][a]<positions[g][i][c]) !=
                   (positions[h][j][b]<positions[h][j][d]) for (a,c),(b,d) in tests)
        }
    selected = eliminate(domains,relations)
    if selected is None:
        return None
    full = []
    for g, options in enumerate(states):
        full.extend(options[selected[g]])
        if g < n:
            full.append(middle[g])
    return tuple(full)


def extensions(vertices, edges):
    """Iteratively enumerate topological orders, including the empty case."""
    outgoing = {v:[] for v in vertices}
    indegree = dict.fromkeys(vertices,0)
    for a,b,_ in edges:
        outgoing[a].append(b)
        indegree[b] += 1
    candidates = {v for v in vertices if indegree[v] == 0}
    prefix = []
    stack = [iter(sorted(candidates))]
    while stack:
        v = next(stack[-1], None)
        if v is None:
            if len(prefix) == len(vertices):
                yield tuple(prefix)
            stack.pop()
            if prefix:
                last = prefix.pop()
                for u in outgoing[last]:
                    candidates.discard(u)
                    indegree[u] += 1
                candidates.add(last)
            continue
        prefix.append(v)
        candidates.remove(v)
        for u in outgoing[v]:
            indegree[u] -= 1
            if indegree[u] == 0:
                candidates.add(u)
        stack.append(iter(sorted(candidates)))


def solve(n, labels):
    arcs, _ = problem(n,labels)
    if not maekawa(n,labels):
        return None
    strips = []
    for start in (0,n):
        vertices = range(start,start+2*n)
        edges = [e for e in arcs if e[0] in vertices and e[1] in vertices]
        # Precheck acyclicity, so every enumeration prefix extends to a leaf.
        out = {v:[] for v in vertices}
        counts = dict.fromkeys(vertices,0)
        for a,b,_ in edges:
            out[a].append(b)
            counts[b] += 1
        queue = [v for v in vertices if counts[v] == 0]
        for v in queue:
            for u in out[v]:
                counts[u] -= 1
                if counts[u] == 0:
                    queue.append(u)
        if len(queue) != len(vertices):
            return None
        strips.append((vertices,edges))
    by_middle = defaultdict(list)
    for r,(vertices,edges) in enumerate(strips):
        local_edges = [(a-vertices.start,b-vertices.start,p) for a,b,p in edges]
        for order in extensions(vertices,edges):
            local = tuple(v-vertices.start for v in order)
            if not valid_order(local,local_edges):
                continue
            key = tuple(v for v in order if n<=v<2*n)
            if r == 0:
                by_middle[key].append(order)
            else:
                for top in by_middle.get(key,()):
                    result = merge(n,top,order)
                    if result is not None:
                        assert valid_order(result,arcs)
                        return result
        if not by_middle:
            return None
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("labels")
    args = parser.parse_args()
    try:
        answer = solve(args.n,args.labels)
    except ValueError as error:
        parser.error(str(error))
    print("infeasible" if answer is None else " ".join(map(str,answer)))
