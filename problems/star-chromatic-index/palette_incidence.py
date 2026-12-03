"""Count and reconstruct star colorings with prescribed vertex palettes."""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import factorial, prod

from pilot import accepts_constraints, named_constraints


def realize(edges, palettes):
    """Return (number of labeled colorings, one witness or None)."""
    incident = defaultdict(list)
    bundles = defaultdict(list)
    for e,(u,v) in enumerate(edges):
        if u == v:
            raise ValueError('expected loopless input')
        incident[u].append((e,v))
        incident[v].append((e,u))
        bundles[frozenset((u,v))].append(e)
    if any(len(ns)>3 for ns in incident.values()):
        raise ValueError('expected subcubic input')
    if any(len(palettes.get(u,()))!=len(incident.get(u,())) for u in incident.keys()|palettes.keys()):
        return 0,None
    multiplicity = prod(factorial(len(ids)) for ids in bundles.values())
    modes = {}
    for v,ns in incident.items():
        choices = []
        for colors in permutations(sorted(palettes[v])):
            if any(c not in palettes[u] for c,(_,u) in zip(colors,ns)):
                continue
            for i,j in combinations(range(len(ns)),2):
                u,w = ns[i][1],ns[j][1]
                if u == w:
                    if colors[i] > colors[j]:
                        break
                elif colors[i] in palettes[w] and colors[j] in palettes[u]:
                    break
            else:
                choices.append(dict(zip((e for e,_ in ns),colors)))
        if not choices:
            return 0,None
        assert len(choices)<=2
        modes[v] = choices

    pending = set(incident)
    count = multiplicity
    witness = [None]*len(edges)
    for root in incident:
        if root not in pending:
            continue
        solutions = []
        for seed in modes[root]:
            fixed = {root:seed}
            queue = [root]
            ok = True
            while queue and ok:
                v = queue.pop()
                for e,u in incident[v]:
                    match = [x for x in modes[u] if x[e] == fixed[v][e]]
                    if len(match)!=1 or (u in fixed and match[0]!=fixed[u]):
                        ok = False
                        break
                    if u not in fixed:
                        fixed[u] = match[0]
                        queue.append(u)
            if ok:
                solutions.append(fixed)
        if not solutions:
            return 0,None
        count *= len(solutions)
        for v,assignment in solutions[0].items():
            pending.remove(v)
            for e,c in assignment.items():
                witness[e] = c
    return count,witness


def palette_table(edges, word):
    table = defaultdict(set)
    for (u,v),c in zip(edges,word,strict=True):
        table[u].add(c)
        table[v].add(c)
    return dict(table)


if __name__ == '__main__':
    tetra = list(combinations(range(4),2))
    cube = [(i,j+4) for i in range(4) for j in range(4) if i!=j]
    cases = [
        (tetra,{i:set(range(4))-{i} for i in range(4)},0),
        (cube,{i:set(range(4))-{i%4} for i in range(8)},2),
        ([(0,1)]*3,{0:{0,1,2},1:{0,1,2}},6),
        ([(0,1),(0,1),(0,2),(1,3)],{0:{0,1,2},1:{0,1,2},2:{2},3:{2}},2),
    ]
    for edges,palettes,expected in cases:
        n,w = realize(edges,palettes)
        assert n==expected
        if n:
            assert palette_table(edges,w)==palettes
            assert accepts_constraints(named_constraints(edges),w)
        print('fixed-palette count',n,'witness',w)

    # Compare every attainable palette profile on a fixed square with a doubled rim.
    edges = [(0,1),(1,2),(2,3),(3,0),(0,1)]
    constraints = named_constraints(edges)
    counts = Counter()
    profiles = set()
    for w in product(range(4), repeat=len(edges)):
        p = palette_table(edges,w)
        key = tuple(frozenset(p[v]) for v in range(4))
        profiles.add(key)
        counts[key] += int(accepts_constraints(constraints,w))
    for key in profiles:
        assert realize(edges,dict(enumerate(key)))[0]==counts[key]
    print(len(profiles),'profiles on the doubled square agree with exhaustive enumeration')
