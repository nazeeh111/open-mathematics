"""Exact order amalgamation for spatially localized ambiguous hinge tests."""
from collections import defaultdict
from itertools import combinations
from math import isqrt

from marked_diagrams import row_patterns
from page_shell import compatible,model
from strip_join import hinges


def prepare(n,labels):
    rows,pages = model(n,labels)
    if rows is None:
        return None
    hinges = [edge for page in pages for edge in page]
    index = {e:i for i,e in enumerate(hinges)}
    spans = [tuple(sorted((a%n,b%n))) for a,b in hinges]
    conflicts = []
    for page in pages:
        for (a,b),(c,d) in combinations(page,2):
            if not (compatible(rows,(a,c,b,d)) or compatible(rows,(c,a,d,b))):
                continue
            if not any(compatible(rows,o) for o in ((a,b,c,d),(c,d,a,b),(a,c,d,b),(c,a,b,d))):
                return None
            i,j = index[a,b],index[c,d]
            l,h = spans[i]
            u,v = spans[j]
            conflicts.append((max(0,l-v,u-h),i,j))
    radii = [0]*len(hinges)
    mass = 0
    for distance,i,j in sorted(conflicts,reverse=True):
        if distance and not radii[i] and not radii[j]:
            radii[i] = radii[j] = distance
            mass += distance
    left = [v%n for v in range(3*n)]
    right = left.copy()
    for (a,b),(l,h),r in zip(hinges,spans,radii):
        for v in (a,b):
            left[v] = min(left[v],max(0,l-r))
            right[v] = max(right[v],min(n-1,h+r))
    for _,i,j in conflicts:
        endpoints = hinges[i]+hinges[j]
        where = max(left[v] for v in endpoints)
        assert where<=min(right[v] for v in endpoints)
    return rows,left,right,mass


def bag_orders(n,column,bag,scale,rows):
    """Interleave independently decoded patterns, pruning precedence violations."""
    groups = defaultdict(list)
    for v in sorted(bag):
        row,c = divmod(v,n)
        distance = abs(c-column)
        annulus = ((distance-1)//scale).bit_length() if distance else 0
        side = c>column if annulus else False
        groups[row,annulus,side].append(v)
    roots = []
    for cells in groups.values():
        root = {}
        for seq in row_patterns(cells,cells[-1]-cells[0]+1):
            if any(rows[b]>>a&1 for a,b in combinations(seq,2)):
                continue
            node = root
            for v in seq:
                node = node.setdefault(v,{})
        if not root:
            return
        roots.append(root)
    pred = {v:sum(1<<w for w in bag if rows[w]>>v&1) for v in bag}
    incident = {v:[] for v in bag}
    for a,b,page in hinges(3,n):
        if a in incident and b in incident:
            incident[a].append((b,page))
            incident[b].append((a,page))
    pending = [((),0,roots,((),(),(),()))]
    while pending:
        order,consumed,nodes,stacks = pending.pop()
        if len(order)==len(bag):
            yield order
            continue
        for i,node in enumerate(nodes):
            for v,child in node.items():
                if pred[v]&~consumed:
                    continue
                updated = list(stacks)
                for other,page in incident[v]:
                    if consumed>>other&1:
                        if not updated[page] or updated[page][-1]!=v:
                            break
                        updated[page] = updated[page][:-1]
                    else:
                        updated[page] = updated[page]+(other,)
                else:
                    pending.append((order+(v,),consumed | (1<<v),nodes[:i]+[child]+nodes[i+1:],updated))


def merge_orders(prefix,bag):
    """Amalgamate two orders agreeing on their common subsequence."""
    known = set(prefix)
    where = {v:i for i,v in enumerate(prefix)}
    cursor = 0
    out = []
    for v in bag:
        if v in known:
            end = where[v]+1
            assert end>cursor
            out.extend(prefix[cursor:end])
            cursor = end
        else:
            out.append(v)
    out.extend(prefix[cursor:])
    return out


def solve(n,labels):
    info = prepare(n,labels)
    if info is None:
        return None
    rows,left,right,mass = info
    scale = 1+isqrt(mass)
    # Each key is the restriction to the next intersection. Store one
    # witness bag and the preceding key for each reachable restriction.
    layers = []
    possible = {()}
    for j in range(n):
        bag = [v for v in range(3*n) if left[v]<=j<=right[v]]
        table = {}
        for order in bag_orders(n,j,bag,scale,rows):
            prior = tuple(v for v in order if left[v]<j)
            if prior not in possible:
                continue
            key = tuple(v for v in order if right[v]>j)
            if key in table:
                continue
            table[key] = prior,order
        if not table:
            return None
        layers.append(table)
        possible = table.keys()
    path = []
    key = ()
    for table in reversed(layers):
        key,order = table[key]
        path.append(order)
    answer = []
    for bag in reversed(path):
        answer = merge_orders(answer,bag)
    return tuple(answer)
