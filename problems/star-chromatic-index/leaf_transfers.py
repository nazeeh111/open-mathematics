"""One-transfer gluing for a connected nontrivial forest component of arbitrary order."""
from itertools import permutations
from rare_color_tree import adjacency, strong_forest, check_ambient, check_exterior, paths_from
from spare_surgery import edge_layers, apply_local
from pilot import accepts_constraints, named_constraints


def glue_tree(edges, old, tree, blank):
    check_ambient(edges, old, blank)
    core = [i for i,(u,v) in enumerate(edges) if u in tree or v in tree]
    outside = [i for i,(u,v) in enumerate(edges) if u not in tree and v not in tree]
    exterior = [edges[i] for i in outside]
    word = [old[i] for i in outside]
    check_exterior(exterior,word)
    groups, sites, arms, layers = {}, {}, {}, {}
    for i in core:
        u,v = edges[i]
        if u in tree and v in tree:
            continue
        x,y = (u,v) if u not in tree else (v,u)
        if x in sites.values():
            raise ValueError("Repeated terminal")
        sites[i] = x
        groups.setdefault(y,[]).append(i)
        layer = edge_layers(exterior,x)
        layers[i] = layer
        if any(word[e]==blank for e,d in layer.items() if d<=3):
            raise ValueError("Occupied local vacancy")
        arms[i] = {word[e] for e,d in layer.items() if d==0}
    adj = adjacency(exterior)
    for x in sites.values():
        _,dist = paths_from(adj,[x])
        if any(y!=x and dist.get(y,6)<6 for y in sites.values()):
            raise ValueError("Exterior terminals too close")
    seed = strong_forest([edges[i] for i in core])
    inner_adj = adjacency([edges[i] for i in core if set(edges[i]) <= tree])
    internal = {frozenset(edges[i]):i for i in core if set(edges[i]) <= tree}
    for labels in permutations(sorted(set(range(6))-{blank})):
        proposed = {i:labels[c] for i,c in zip(core,seed)}
        for group in groups.values():
            if len(group)==3 and any(
                    proposed[a] in arms[b] and proposed[b] in arms[a]
                    for a,b in permutations(group,2)):
                break
            if len(group)==2:
                a,b = group
                if proposed[a] in arms[b] and proposed[b] in arms[a]:
                    proposed[a],proposed[b] = proposed[b],proposed[a]
                    if proposed[a] in arms[b] and proposed[b] in arms[a]:
                        if len(tree) <= 3:
                            break
                        x = next(v for v in edges[a] if v in tree)
                        z = inner_adj[x][0][0]
                        neighbors = sorted(u for u,_ in inner_adj[z])
                        if len(neighbors)<2:
                            raise ValueError("Expected a connected tree")
                        w = neighbors[(neighbors.index(x)+1)%len(neighbors)]
                        proposed[a] = proposed[internal[frozenset((z,w))]]
        else:
            break
    else:
        raise ValueError("Every permutation is obstructed")
    result = list(old)
    for i,c in proposed.items():
        result[i] = c
    for i in sites:
        apply_local(word,layers[i],[(result[i],blank)])
    for i,c in zip(outside,word):
        result[i] = c
    assert accepts_constraints(named_constraints(edges),result)
    return result


def replay():
    # Make every pair of pendants at the leaves of this internal claw
    # exceptional for the initial identity labeling.
    tree = {0,1,2,3}
    core = [(0,i) for i in (1,2,3)]
    for i in (1,2,3):
        core.extend([(i,2*i+4),(i,2*i+5)])
    seed = strong_forest(core)
    edges, old = list(core), [None]*len(core)
    for i in range(3,9):
        x = core[i][1]
        for j,c in enumerate(seed[3+2*((i-3)//2):5+2*((i-3)//2)]):
            edges.append((x,100+2*i+j))
            old.append(c)
    result = glue_tree(edges,old,tree,5)
    assert all(result[i] in seed[:3] for i in (3,5,7))
    print("Three exceptional sibling pairs repaired at one parent")


if __name__ == '__main__':
    replay()
