"""Minimum number of pairwise cell-disjoint inverse flips giving a path or cycle.

A root has three slots. A slot is null (no attachment) or a list of the two
slots produced by the edge stacking at that cell. All labels are generated
combinatorially. Degree and connectivity are checked at separators of size 1
or 2. The optional small exhaustive comparison constructs actual cell duals.
"""
import argparse
from functools import cache
from itertools import combinations, product
import json


def cell(*labels):
    return tuple(sorted(labels))


def make_blocks(shape):
    if len(shape) != 3:
        raise ValueError("the root must have three slots")
    rim = ((2,3), (3,4), (4,2))
    root = tuple(cell(0,1,x,y) for x,y in rim)
    blocks = [root]
    children = [[]]
    parents = [None]

    def grow(branch, parent, p, q, x, y):
        if branch is None:
            return
        if not isinstance(branch, (list, tuple)) or len(branch) != 2:
            raise ValueError("each attached triangle supplies two slots")
        i = len(blocks)
        z = i + 4
        blocks.append((cell(p,q,x,y), cell(z,p,x,y), cell(z,q,x,y)))
        children.append([])
        parents.append(parent)
        children[parent].append(i)
        for s,u in zip(branch,(p,q)):
            grow(s, i, x, y, z, u)

    for b,(x,y) in zip(shape,rim):
        grow(b,0,0,1,x,y)
    return blocks,children,parents


def inverse(block):
    axis = set.intersection(*(set(t) for t in block))
    rim = set.union(*(set(t) for t in block)) - axis
    assert len(axis) == 2 and len(rim) == 3
    return tuple(cell(u,*rim) for u in sorted(axis))


def canonical_groups(groups):
    return tuple(sorted(tuple(sorted(g)) for g in groups))


def join(groups, links):
    """Coarsen an equivalence relation using one child or local edge."""
    parts = list(map(set,groups))
    for link in links:
        touched = [g for g in parts if g.intersection(link)]
        if len(touched) > 1:
            for g in touched:
                parts.remove(g)
            parts.append(set.union(*touched))
    return canonical_groups(parts)


def optimal(shape):
    blocks,children,parents = make_blocks(shape)
    new = list(map(inverse,blocks))

    @cache
    def separator(i,j,flip_i,flip_j):
        if flip_i: return new[i]
        if flip_j: return new[j]
        t, = set(blocks[i]) & set(blocks[j])
        return (t,)

    @cache
    def visit(i, parent_flip, flip):
        if parent_flip and flip: return {}
        parent = parents[i]
        outgoing = () if parent is None else separator(i,parent,flip,parent_flip)
        answers = {}
        for flags in product((False,True),repeat=len(children[i])):
            if flip and any(flags): continue
            mapped = {}
            for j,f in zip(children[i],flags):
                if f:
                    old, = set(blocks[i]) & set(blocks[j])
                    mapped[old] = new[j]
            if parent_flip:
                old, = set(blocks[i]) & set(blocks[parent])
                mapped[old] = new[parent]
            if flip:
                bag = new[i]
                links = [bag]
            else:
                bag = tuple(sorted(t for s in blocks[i] for t in mapped.get(s,(s,))))
                links = []
                for u,v in combinations(blocks[i],2):
                    face = set(u)&set(v)
                    a, = [t for t in mapped.get(u,(u,)) if face <= set(t)]
                    b, = [t for t in mapped.get(v,(v,)) if face <= set(t)]
                    links.append((a,b))
            idx = {v:k for k,v in enumerate(bag)}
            isolated = tuple((k,) for k in range(len(bag)))
            states = {}
            for mask in range(1 << len(links)):
                used = [(idx[a],idx[b]) for k,(a,b) in enumerate(links) if mask >> k & 1]
                degree = tuple(sum(k in e for e in used) for k in range(len(bag)))
                states[degree,join(isolated,used),0] = int(flip)
            for j,flag in zip(children[i],flags):
                sep = separator(j,i,flag,flip)
                pos = [idx[v] for v in sep]
                next_states = {}
                for (d,parts,ends),cost in states.items():
                    for (cd,cparts,ce),child_cost in visit(j,flip,flag).items():
                        if ends + ce > 2: continue
                        total = list(d)
                        for p,amount in zip(pos,cd):
                            total[p] += amount
                        if max(total) > 2: continue
                        key = (tuple(total), join(parts,([pos[k] for k in g] for g in cparts)), ends+ce)
                        val = cost+child_cost
                        if val < next_states.get(key,float('inf')):
                            next_states[key] = val
                states = next_states
            keep = [idx[v] for v in outgoing]
            remap = {v:k for k,v in enumerate(keep)}
            for (d,parts,ends),cost in states.items():
                forgotten = [s for k,s in enumerate(d) if k not in remap]
                if 0 in forgotten or ends + forgotten.count(1) > 2: continue
                if parent is None:
                    if len(parts) > 1: continue
                    small = ()
                else:
                    restrict = [[remap[k] for k in g if k in remap] for g in parts]
                    if not all(restrict): continue
                    small = canonical_groups(restrict)
                key = tuple(d[k] for k in keep),small,ends+forgotten.count(1)
                answers[key] = min(cost, answers.get(key,float('inf')))
        return answers

    def minimum(ends):
        vals = [cost for flip in (False,True)
                for (_,_,e),cost in visit(0,False,flip).items() if e == ends]
        return min(vals,default=None)

    return minimum(2),minimum(0)


def brute(shape):
    """Independent enumeration of all allowed flip sets and simple dual paths."""
    blocks,_,parents = make_blocks(shape)
    best = [None,None]
    original = set().union(*blocks)
    for mask in range(1 << len(blocks)):
        selected = [i for i in range(len(blocks)) if mask >> i & 1]
        if any(parents[i] in selected for i in selected): continue
        cells = set(original)
        for i in selected:
            cells.difference_update(blocks[i])
            cells.update(inverse(blocks[i]))
        rows = list(map(set,cells))
        adj = [sum(1<<j for j,b in enumerate(rows) if len(a&b)==3) for a in rows]
        full = (1<<len(rows))-1
        for cyc in (False,True):
            if best[cyc] is not None and best[cyc] <= len(selected): continue
            if cyc and len(rows) < 3: continue
            def has(start):
                @cache
                def extend(i,remain):
                    if not remain: return not cyc or bool(adj[i] & (1<<start))
                    opts = adj[i] & remain
                    while opts:
                        bit = opts & -opts
                        if extend(bit.bit_length()-1,remain ^ bit): return True
                        opts ^= bit
                    return False
                return extend(start,full^(1<<start))
            if any(has(s) for s in (range(1) if cyc else range(len(rows)))):
                best[cyc] = len(selected)
    return tuple(best)


def complete(h):
    branch = None
    for _ in range(h):
        branch = (branch,branch)
    return (branch,branch,branch)


@cache
def branches(n):
    if n == 0: return (None,)
    return tuple((l,r) for j in range(n) for l in branches(j) for r in branches(n-1-j))


def shapes(n):
    for a in range(n+1):
        for b in range(n-a+1):
            yield from product(branches(a),branches(b),branches(n-a-b))


def check_clean_pendant(height):
    """Check the clean-branch cut with arbitrary additional exterior contacts."""
    if height not in (2, 3):
        raise ValueError("expected height two or three")
    blocks,children,parents = make_blocks(complete(height + 1))
    root = children[0][0]
    guard, = set(blocks[root]) & set(blocks[0])
    guard = set(guard)

    def subtree(i):
        return [i] + [v for j in children[i] for v in subtree(j)]

    nodes = subtree(root)
    original = set().union(*(blocks[i] for i in nodes))
    upper = root if height == 2 else children[root][0]
    lower = children[upper][0]
    checked = 0
    for mask in range(1 << len(nodes)):
        selected = {v for i,v in enumerate(nodes) if mask >> i & 1}
        if any(parents[v] in selected for v in selected): continue
        removed = set().union(*(blocks[v] for v in selected))
        added = set().union(*(inverse(blocks[v]) for v in selected))
        cells = {frozenset(t) for t in (original-removed) | added if not set(t) <= guard}
        active = next((v for v in (upper,lower) if v in selected),None)
        cut = (set(blocks[upper]) & set(blocks[lower]) if active is None
               else set(inverse(blocks[active])))
        cut = set(map(frozenset,cut))
        assert cut <= cells
        unseen = cells-cut
        private_parts = 0
        while unseen:
            stack = [unseen.pop()]
            reaches_guard = False
            while stack:
                t = stack.pop()
                reaches_guard |= len(t & guard) >= 3
                fresh = {x for x in unseen if len(x & t) == 3}
                unseen -= fresh
                stack.extend(fresh)
            private_parts += not reaches_guard
        assert private_parts >= len(cut)
        checked += 1
    return checked


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--tree', help='JSON array of three rooted slots')
    parser.add_argument('--crosscheck', action='store_true')
    args = parser.parse_args()
    if args.tree:
        print("path, cycle:", optimal(json.loads(args.tree)))
    else:
        for h in range(5):
            result = optimal(complete(h))
            assert result == [(0,0),(1,3),(5,None),(None,None),(None,None)][h]
            print(f"depth {h}: path, cycle = {result}")
        if args.crosscheck:
            checked = 0
            for n in range(5):
                for shape in shapes(n):
                    assert optimal(shape) == brute(shape)
                    checked += 1
            print("Independent comparisons on ordered trees:", checked)
            print("Clean branch cut checks at heights two and three:",
                  [check_clean_pendant(h) for h in (2, 3)])
