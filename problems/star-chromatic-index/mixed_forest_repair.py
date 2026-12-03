"""Construct a star six-coloring across a forest, using locally tested terminal moves."""
from itertools import combinations, product
from independent_blanks import NAMES
from pilot import named_constraints, accepts_constraints
from rare_color_tree import adjacency, paths_from, check_ambient, check_exterior
from spare_surgery import edge_layers
from strong_insertion import fits


def terminal_options(edges, old, x, fresh):
    adj = adjacency(edges)
    layer = edge_layers(edges,x)
    flanks = [e for _,e in adj[x]]
    first = {old[e] for e in flanks}
    vacant = NAMES - {old[e] for e,d in layer.items() if d<=3}
    tests = named_constraints(edges+[(x,fresh)])
    for p in range(6):
        moves=[{}]
        if p in first:
            e=next(e for e in flanks if old[e]==p)
            moves.extend({e:t} for t in NAMES-{p})
        else:
            second=[e for e,d in layer.items() if d==1 and old[e]==p]
            if len(second)==1:
                moves.extend({second[0]:t} for t in NAMES-{p})
        for b in vacant:
            moves.append({e:b for e,d in layer.items() if d<=1 and old[e]==p})
        seen=set()
        for change in moves:
            word=list(old)
            for e,t in change.items():
                word[e]=t
            if not accepts_constraints(tests,word+[p]):
                continue
            arms=frozenset(word[e] for e in flanks)
            stops=frozenset(word[e] for u,e in adj[x]
                            if any(word[j]==p for _,j in adj[u] if j!=e))
            key=p,arms,stops
            if key not in seen:
                seen.add(key)
                yield key,change


def repair(edges,old,inside):
    inside=set(inside)
    check_ambient(edges,old,5)
    ids=[i for i,uv in enumerate(edges) if inside.isdisjoint(uv)]
    ext=[edges[i] for i in ids]
    base=[old[i] for i in ids]
    check_exterior(ext,base)
    adj=adjacency(edges)
    ext_adj=adjacency(ext)
    cuts=[v for u in inside for v,_ in adj[u] if v not in inside]
    if len(cuts)!=len(set(cuts)):
        raise ValueError("Repeated exterior terminal")
    fresh=max([*inside,*(v for uv in edges for v in uv)],default=-1)+1
    opts={}
    for x in cuts:
        _,dist=paths_from(ext_adj,[x])
        if any(y!=x and dist.get(y,7)<7 for y in cuts):
            raise ValueError("Exterior separation below seven")
        opts[x]=list(terminal_options(ext,base,x,fresh))
    result=list(old)
    visited=set()
    for root in sorted(inside):
        if root in visited:
            continue
        parent={root:None}
        order=[root]
        rows={}
        for u in order:
            rows[u]=[(v,e) for v,e in adj[u] if e!=parent[u]]
            for v,e in rows[u]:
                if v in inside:
                    if v in parent:
                        raise ValueError("Interior cycle")
                    parent[v]=e
                    order.append(v)
        visited.update(order)
        answers={}
        for u in reversed(order):
            states=[(None,frozenset())] if u==root else [
                (c,frozenset(q)) for n in (1,2,3) for q in combinations(range(6),n) for c in q]
            for incoming,previous in states:
                lists=[opts[v] if v in opts else
                       [((p,frozenset(),frozenset()),{}) for p in NAMES-previous]
                       for v,_ in rows[u]]
                for picks in product(*lists):
                    names=[k[0] for k,_ in picks]
                    if previous.intersection(names) or any(not fits(l,r) for (l,_),(r,_) in combinations(picks,2)):
                        continue
                    if any(incoming in k[2] for k,_ in picks):
                        continue
                    palette=frozenset(names) | (set() if incoming is None else {incoming})
                    if all((v,p,palette) in answers for (v,_),p in zip(rows[u],names) if v in inside):
                        answers[u,incoming,previous]=(picks,palette)
                        break
        stack=[(root,None,frozenset())]
        if stack[0] not in answers:
            return None
        while stack:
            u,c,q=stack.pop()
            picks,palette=answers[u,c,q]
            for (v,e),((p,_,_),change) in zip(rows[u],picks):
                result[e]=p
                for j,t in change.items():
                    result[ids[j]]=t
                if v in inside:
                    stack.append((v,p,palette))
    assert accepts_constraints(named_constraints(edges),result)
    return result


def replay():
    # Six dense strongly colored forward trees and a branched core.
    edges=[(0,i) for i in (1,2,3)]
    old=[None]*3
    for i in range(6):
        x=10+10*i
        edges.append((1+i//2,x))
        old.append(None)
        for (a,b),c in zip([(0,1),(0,2),(1,3),(1,4),(2,5),(2,6)],range(6)):
            edges.append((x+a,x+b))
            old.append((c+i)%6)
    assert repair(edges,old,range(4)) is not None
    print("Verified a branched core with six locally strong terminals using all six names")


if __name__=='__main__':
    replay()
