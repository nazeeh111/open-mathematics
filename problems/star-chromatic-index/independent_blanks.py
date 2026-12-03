"""Reattach an induced forest with independent local vacancies in a six-color exterior."""
from itertools import combinations, permutations
from rare_color_tree import adjacency, paths_from, check_ambient, check_exterior
from spare_surgery import edge_layers, apply_local
from pilot import accepts_constraints, named_constraints

NAMES = frozenset(range(6))


def residual(site, p):
    arms, blank = site
    return (arms-{p})|{blank} if p in arms else arms


def compatible(s, p, t, q):
    return p != q and (q not in residual(s,p) or p not in residual(t,q))


def restore(edges, old, inside):
    inside = set(inside)
    check_ambient(edges,old,5)
    external = [i for i,e in enumerate(edges) if inside.isdisjoint(e)]
    ext = [edges[i] for i in external]
    word = [old[i] for i in external]
    check_exterior(ext,word)
    adj, sites, layers = {}, {}, {}
    for i,(u,v) in enumerate(edges):
        if u in inside or v in inside:
            for x,y in ((u,v),(v,u)):
                if x in inside:
                    adj.setdefault(x,[]).append((y,i))
                else:
                    if x in sites:
                        raise ValueError("Repeated cut terminal")
                    layer = edge_layers(ext,x)
                    arms = {word[j] for j,d in layer.items() if d==0}
                    blanks = NAMES-{word[j] for j,d in layer.items() if d<=3}
                    if not blanks:
                        raise ValueError("No local vacancy")
                    sites[x] = arms,min(blanks)
                    layers[x] = layer
    outside_adj = adjacency(ext)
    for x in sites:
        _,dist = paths_from(outside_adj,[x])
        if any(y!=x and dist.get(y,6)<6 for y in sites):
            raise ValueError("Close cut terminals")
    def options(row, previous):
        for names in permutations(sorted(NAMES-previous),len(row)):
            cuts = [(sites[x],c) for (x,_),c in zip(row,names) if x in sites]
            if all(compatible(s,p,t,q) for (s,p),(t,q) in combinations(cuts,2)):
                yield names
    result = list(old)
    visited = set()
    for root in sorted(inside):
        if root in visited:
            continue
        visited.add(root)
        queue = [(root,None,frozenset())]
        for u,incoming,previous in queue:
            row = [(x,e) for x,e in adj.get(u,[]) if e!=incoming]
            for names in options(row,previous):
                palette = set(names)
                if incoming is not None:
                    palette.add(result[incoming])
                if all(next(options([(y,i) for y,i in adj[x] if i!=e],palette),None)
                       is not None for x,e in row if x in inside):
                    break
            else:
                raise AssertionError("Forest decoration could not extend")
            for (x,e),c in zip(row,names):
                result[e] = c
                if x in inside:
                    if x in visited:
                        raise ValueError("Interior cycle")
                    visited.add(x)
                    queue.append((x,e,palette))
                else:
                    apply_local(word,layers[x],[(c,sites[x][1])])
    for e,c in zip(external,word):
        result[e]=c
    assert accepts_constraints(named_constraints(edges),result)
    return result


def replay():
    D = {0,1,2}
    sites = [(set(a),b) for b in NAMES for a in combinations(sorted(NAMES-{b}),2)]
    for s in sites:
        for t in sites:
            assert any(compatible(s,p,t,q) for p,q in permutations(D,2)) == (
                s[0]|{s[1]}!=D or t[0]|{t[1]}!=D)
    # Six exterior paths with different five-name palettes. No name is
    # vacant at all sites; every local guard has exactly one vacancy.
    forest = {0,1,2,3}
    edges = [(0,i) for i in (1,2,3)]
    old = [None]*3
    for i in range(6):
        x=10+10*i
        edges.append((1+i//2,x))
        old.append(None)
        colors=sorted(NAMES-{i})
        for (a,b),c in zip([(0,1),(0,2),(1,3),(1,4),(2,5)],colors):
            edges.append((x+a,x+b))
            old.append(c)
    restore(edges,old,forest)
    print("3,600 ordered decorations checked; six distinct local vacancies verified")


if __name__=='__main__':
    replay()
