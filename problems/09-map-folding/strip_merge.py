"""Exact shuffle constraints for two prescribed, individually valid strip orders."""
from collections import defaultdict
from itertools import product

from strip_join import hinges, orders


def crossing_clauses(n, upper, lower):
    middle = tuple(c for c in upper if n <= c < 2*n)
    if middle != tuple(c for c in lower if n <= c < 2*n):
        raise ValueError('middle orders differ')
    gap = {}
    for order in (upper, lower):
        count = 0
        for c in order:
            if n <= c < 2*n:
                count += 1
            else:
                gap[c] = count
    us = [c for c in upper if c < n]
    ds = [c for c in lower if c >= 2*n]
    variables = {(a,b): i for i,(a,b) in enumerate(product(us,ds),1) if gap[a] == gap[b]}

    def x(a,b):
        if gap[a] != gap[b]:
            return gap[a] < gap[b]
        return variables[a,b]

    def neg(lit):
        return not lit if type(lit) is bool else -lit

    clauses = []
    def add(*lits):
        if any(v is True for v in lits):
            return
        clauses.append(tuple(v for v in lits if v is not False))

    for a,b in zip(us,us[1:]):
        for c in ds:
            add(neg(x(b,c)),x(a,c))
    for c,d in zip(ds,ds[1:]):
        for a in us:
            add(neg(x(a,c)),x(a,d))

    def directed_hinges(chain):
        rank = {v: i for i, v in enumerate(chain)}
        first = min(chain)
        for a in range(first, first+n-1):
            b = a+1
            yield ((a,b) if rank[a] < rank[b] else (b,a)), (a-first)%2

    for (u,v), s in directed_hinges(us):
        for (d,e), t in directed_hinges(ds):
            if s == t:
                add(neg(x(u,d)),x(v,d),neg(x(v,e)))
                add(x(u,d),neg(x(u,e)),x(v,e))
    return variables, clauses


def binary_feasible(clauses):
    """2-SAT implication graph. Unconstrained variables need no vertices."""
    graph, back = defaultdict(list), defaultdict(list)
    for clause in clauses:
        if not clause:
            return False
        if len(clause) > 2:
            continue
        a,b = clause[0],clause[-1]
        for u,v in ((-a,b),(-b,a)):
            graph[u].append(v)
            back[v].append(u)
    seen = set()
    post = []
    for root in list(graph) + list(back):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(graph[root]))]
        while stack:
            v, edges = stack[-1]
            w = next(edges, None)
            if w is None:
                post.append(v)
                stack.pop()
            elif w not in seen:
                seen.add(w)
                stack.append((w,iter(graph[w])))
    seen.clear()
    for u in reversed(post):
        if u in seen:
            continue
        comp, todo = set(), [u]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                comp.add(v)
                todo.extend(back[v])
        if any(-v in comp for v in comp):
            return False
    return True


def census(n):
    def projections(o):
        return tuple(c for c in o if c < 2*n), tuple(c for c in o if c >= n)
    full = {projections(o) for o in orders(3,n)}
    ups, downs = defaultdict(list), defaultdict(list)
    for o in orders(2,n):
        ups[tuple(c for c in o if c >= n)].append(o)
        downs[tuple(c+n for c in o if c < n)].append(tuple(c+n for c in o))
    counts = [0,0,0,0]
    first = None
    for m in ups:
        for u,d in product(ups[m],downs[m]):
            _, clauses = crossing_clauses(n,u,d)
            actual = (u,d) in full
            success = binary_feasible(clauses)
            assert success or not actual
            counts[0] += 1
            counts[1] += actual
            counts[2] += success
            counts[3] += all(len(k)<=2 for k in clauses)
            if success and not actual and first is None:
                first = (u,d)
    print(n, counts, 'false-positive example', first, flush=True)


if __name__ == '__main__':
    import sys
    upper = (1,7,6,8,2,3,9,0,10,4,5,11)
    lower = (13,7,6,12,8,14,15,9,10,11,17,16)
    trial = (1,13,7,6,12,8,14,2,15,3,9,0,10,4,5,11,17,16)
    assert tuple(v for v in trial if v < 12) == upper
    assert tuple(v for v in trial if v >= 6) == lower
    variables, clauses = crossing_clauses(6, upper, lower)
    true_ids = {key for (a,b),key in variables.items() if trial.index(a)<trial.index(b)}
    missed = [cs for cs in clauses if not any((abs(v) in true_ids)==(v>0) for v in cs)]
    assert len(missed)==1 and len(missed[0])==3 and binary_feasible(clauses)
    print('Six-column prescribed-order example passes the binary clauses.')
    for arg in sys.argv[1:]:
        census(int(arg))
