"""Quadratic recognition when both strip hinge DAGs force their layer orders."""
from collections import defaultdict
from itertools import combinations, permutations

from closure import problem


def unique_topological(vertices, arcs):
    """Return the sole order, or None when the DAG test does not apply."""
    successors = {v: [] for v in vertices}
    indegree = dict.fromkeys(vertices, 0)
    for a, b, _ in arcs:
        successors[a].append(b)
        indegree[b] += 1
    ready = [v for v in vertices if indegree[v] == 0]
    order = []
    while ready:
        if len(ready) != 1:
            return None
        a = ready.pop()
        order.append(a)
        for b in successors[a]:
            indegree[b] -= 1
            if indegree[b] == 0:
                ready.append(b)
    return order if len(order) == len(vertices) else None


def alternates(a, b, c, d):
    lo, hi = sorted((a, b))
    return (lo < c < hi) != (lo < d < hi)


def strip_valid(order, arcs):
    rank = {v: i for i, v in enumerate(order)}
    return all(not alternates(rank[a], rank[b], rank[c], rank[d])
               for (a, b, s), (c, d, t) in combinations(arcs, 2) if s == t)


def local_merge(n, chains, ports, forbidden):
    """Produce a shuffle with the given order of ports, or None."""
    top, bottom = chains
    position = {v: (k, i+1) for k, chain in enumerate(chains)
                for i, v in enumerate(chain)}
    predecessors = {v: [position[w] for w in ports[:i]] for i, v in enumerate(ports)}
    p, q = len(top), len(bottom)
    # At a turn, the last hinge opened must not close after the other hinge.
    parent = {(0, 0, 2): None}
    for i in range(p+1):
        for j in range(q+1):
            consumed = (i, j)
            forbid_turn = (0 < i < p and 0 < j < q and
                           min(top[i-1], top[i]) % n % 2 ==
                           min(bottom[j-1], bottom[j]) % n % 2)
            for previous in (0, 1, 2):
                here = (i, j, previous)
                if here not in parent:
                    continue
                for k, chain in enumerate(chains):
                    if consumed[k] == len(chain) or (forbid_turn and previous != k):
                        continue
                    v = chain[consumed[k]]
                    if (v, consumed[1-k]) in forbidden:
                        continue
                    if any(consumed[t] < needed for t, needed in predecessors.get(v, ())):
                        continue
                    nxt = (i + (k == 0), j + (k == 1), k)
                    parent[nxt] = here
    goal = next(((p, q, k) for k in (0, 1, 2) if (p, q, k) in parent), None)
    if goal is None:
        return None
    result = []
    while parent[goal] is not None:
        i, j, k = goal
        result.append(chains[k][(i, j)[k]-1])
        goal = parent[goal]
    return result[::-1]


def merge(n, upper, lower):
    """Merge valid orders whose outer run in every gap is a monotone column interval."""
    middle = [v for v in upper if n <= v < 2*n]
    if middle != [v for v in lower if n <= v < 2*n]:
        return None
    chains = [([], []) for _ in range(n+1)]
    gap = {}
    index = {}
    for k, order in enumerate((upper, lower)):
        g = 0
        for v in order:
            if n <= v < 2*n:
                g += 1
            else:
                chain = chains[g][k]
                gap[v] = g
                index[v] = len(chain)
                chain.append(v)
    for group in chains:
        for chain in group:
            if chain and abs(chain[-1]-chain[0]) != len(chain)-1:
                raise ValueError('gap does not form a monotone interval')
            if any(abs(a-b) != 1 for a,b in zip(chain, chain[1:])):
                raise ValueError('gap skips an outer-row cell')

    bridges = [(a, a+1) for start in (0, 2*n) for a in range(start, start+n-1)
               if gap[a] != gap[a+1]]
    ports = [set() for _ in chains]
    for a,b in bridges:
        ports[gap[a]].add(a)
        ports[gap[b]].add(b)
    states = [list(permutations(sorted(vertices))) for vertices in ports]
    forbidden = [set() for _ in chains]
    illegal = defaultdict(set)
    neighbors = defaultdict(set)

    for a in range(n-1):
        for c in range(2*n + a%2, 3*n-1, 2):
            b,d = a+1,c+1
            ga,gb,gc,gd = (gap[v] for v in (a,b,c,d))
            if ga == gb or gc == gd:
                # Two internal hinges in one gap are handled by the turn test.
                # With exactly one internal hinge, a bridge end cannot split it.
                if ga == gb and gc != gd:
                    for v in (c,d):
                        if gap[v] == ga:
                            forbidden[ga].add((v, max(index[a],index[b])))
                elif gc == gd and ga != gb:
                    for v in (a,b):
                        if gap[v] == gc:
                            forbidden[gc].add((v, max(index[c],index[d])))
                continue

            shared = sorted({ga,gb} & {gc,gd})
            if not shared:
                if alternates(ga,gb,gc,gd):
                    return None
                continue

            def crosses(placements):
                def key(v):
                    order = placements.get(gap[v], ())
                    return (gap[v], order.index(v) if order else 0)
                return alternates(key(a),key(b),key(c),key(d))

            if len(shared) == 1:
                g, = shared
                states[g] = [s for s in states[g] if not crosses({g:s})]
            else:
                g,h = shared
                neighbors[g].add(h)
                neighbors[h].add(g)
                for s in states[g]:
                    for t in states[h]:
                        if crosses({g:s,h:t}):
                            illegal[g,h].add((s,t))
                            illegal[h,g].add((t,s))

    solutions = [{s: value for s in options
                  if (value := local_merge(n, group, s, banned)) is not None}
                 for group,options,banned in zip(chains,states,forbidden)]
    if any(not options for options in solutions):
        return None
    chosen = {}
    for start in range(n+1):
        if start in chosen or len(neighbors[start]) > 1:
            continue
        path = [start]
        while True:
            previous = {path[-2]} if len(path) > 1 else set()
            nexts = neighbors[path[-1]] - previous
            if not nexts:
                break
            child, = nexts
            path.append(child)
        parents = []
        feasible = list(solutions[start])
        for g,h in zip(path,path[1:]):
            back = {}
            for t in solutions[h]:
                for s in feasible:
                    if (s,t) not in illegal[g,h]:
                        back[t] = s
                        break
            if not back:
                return None
            feasible = list(back)
            parents.append(back)
        state = feasible[0]
        for k in range(len(path)-1,-1,-1):
            g = path[k]
            chosen[g] = solutions[g][state]
            if k:
                state = parents[k-1][state]
    assert len(chosen) == n+1
    result = []
    for g in range(n+1):
        result.extend(chosen[g])
        if g < n:
            result.append(middle[g])
    return result


def recognize(n, bits):
    """Return ('outside', None), ('no', None), or ('yes', full bottom-to-top order)."""
    arcs,_ = problem(n, bits)
    orders = []
    for start in (0, n):
        cells = range(start, start+2*n)
        strip = [edge for edge in arcs if edge[0] in cells and edge[1] in cells]
        order = unique_topological(cells,strip)
        if order is None:
            return 'outside', None
        orders.append((order,strip))
    if any(not strip_valid(order,strip) for order,strip in orders):
        return 'no', None
    result = merge(n, orders[0][0], orders[1][0])
    return ('no', None) if result is None else ('yes', result)


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int)
    p.add_argument('bits')
    args = p.parse_args()
    print(*recognize(args.n,args.bits))
