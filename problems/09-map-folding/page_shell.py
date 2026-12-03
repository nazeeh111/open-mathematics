"""One-page matching scheduling and exact physical four-page recognition."""
from itertools import combinations

from closure import maekawa
from strip_join import hinges


def relation(n, edges):
    rows = [0]*n
    for a,b in edges:
        rows[a] |= 1<<b
    for z in range(n):
        for a in range(n):
            if rows[a]>>z&1:
                rows[a] |= rows[z]
    if any(row>>a&1 for a,row in enumerate(rows)):
        return None
    return rows


def impose(rows, a, b):
    """Add one strict relation to a transitive DAG; None means a cycle."""
    if a==b or rows[b]>>a&1:
        return None
    if rows[a]>>b&1:
        return rows
    after = rows[b] | (1<<b)
    return [row|after if i==a or row>>a&1 else row for i,row in enumerate(rows)]


def shell(rows, matching):
    """Find a topological order with one noncrossing directed matching.

    rows is the transitive strict precedence relation, including pair directions.
    """
    if rows is None:
        return None
    covered = {v for e in matching for v in e}
    objects = list(matching)+[(v,) for v in range(len(rows)) if v not in covered]
    if len(covered)!=2*len(matching) or any(not rows[a]>>b&1 for a,b in matching):
        raise ValueError("expected disjoint directed pairs in the supplied relation")

    result = []
    pending = [objects] if objects else []
    while pending:
        group = pending.pop()
        if isinstance(group,int):
            result.append(group)
            continue
        if len(group)==1:
            result.extend(group[0])
            continue
        adj = [0]*len(group)
        for i,g in enumerate(group):
            after = rows[g[0]] | rows[g[-1]]
            for j,h in enumerate(group):
                if i!=j and any(after>>v&1 for v in h):
                    adj[i] |= 1<<j
        for z in range(len(group)):
            for i,row in enumerate(adj):
                if row>>z&1:
                    adj[i] |= adj[z]
        # SCCs in topological order: strict successors decrease the count
        # of reachable objects (including the present object itself).
        order = sorted(range(len(group)),key=lambda i:-(adj[i]|1<<i).bit_count())
        components = []
        used = set()
        for i in order:
            if i in used:
                continue
            comp = [j for j in order if i==j or adj[i]>>j&1 and adj[j]>>i&1]
            components.append([group[j] for j in comp])
            used.update(comp)
        if len(components)>1:
            pending.extend(reversed(components))
            continue
        vertices = [v for g in group for v in g]
        for g in group:
            if len(g)==2:
                a,b = g
                if all(not (rows[v]>>a&1 or rows[b]>>v&1) for v in vertices):
                    result.append(a)
                    pending.extend([b,[h for h in group if h!=g]])
                    break
        else:
            return None
    return result


def model(n,labels):
    edges = list(hinges(3,n))
    if n<1 or len(labels)!=len(edges) or set(labels)-{'0','1'}:
        raise ValueError("expected a positive width and 5n-3 binary labels")
    pages = [[] for _ in range(4)]
    for (a,b,p),bit in zip(edges,labels):
        if int(bit)^(sum(divmod(a,n))%2):
            a,b = b,a
        pages[p].append((a,b))
    rows = relation(3*n,[e for page in pages for e in page]) if maekawa(n,labels) else None
    return rows,pages


def compatible(rows, order):
    return all(not rows[b]>>a&1 for a,b in combinations(order,2))


def conflicts(rows,page):
    return [(a,b,c,d) for (a,b),(c,d) in combinations(page,2)
            if compatible(rows,(a,c,b,d)) or compatible(rows,(c,a,d,b))]


def solve(n,labels):
    """Branch only on potentially alternating pairs outside the chosen page."""
    rows,pages = model(n,labels)
    if rows is None:
        return None
    conflicts_by_page = [conflicts(rows,page) for page in pages]
    free = max(range(4),key=lambda p:len(conflicts_by_page[p]))
    tests = [e for p,group in enumerate(conflicts_by_page) if p!=free for e in group]
    pending = [rows]
    while pending:
        current = pending.pop()
        witness = shell(current,pages[free])
        if witness is None:
            continue
        rank = {v:i for i,v in enumerate(witness)}
        for a,b,c,d in tests:
            if not (rank[a]<rank[c]<rank[b]<rank[d] or rank[c]<rank[a]<rank[d]<rank[b]):
                continue
            for order in ((a,b,c,d),(c,d,a,b),(a,c,d,b),(c,a,b,d)):
                if compatible(current,order):
                    child = current
                    for x,y in zip(order,order[1:]):
                        child = impose(child,x,y)
                    pending.append(child)
            break
        else:
            return witness
    return None


def page_closure(n,labels):
    """Propagate all forced binary comparisons of each whole page to a fixed point."""
    rows,pages = model(n,labels)
    if rows is None:
        return None
    while True:
        start = rows
        for page in pages:
            if shell(rows,page) is None:
                return None
            for a,b in combinations(range(3*n),2):
                if (rows[a]>>b | rows[b]>>a)&1:
                    continue
                for x,y in ((a,b),(b,a)):
                    if shell(impose(rows,x,y),page) is None:
                        rows = impose(rows,y,x)
                        break
        if rows==start:
            return rows


def pair_support_test(n,labels):
    """Necessary 2-SAT test using every two-comparison consequence of one page."""
    rows = page_closure(n,labels)
    if rows is None:
        return False
    _,pages = model(n,labels)
    literals = []
    for a,b in combinations(range(3*n),2):
        if not ((rows[a]>>b | rows[b]>>a)&1):
            literals.extend(((a,b),(b,a)))
    implications = [0]*len(literals)
    for i,pair in enumerate(literals):
        first = impose(rows,*pair)
        for j in range(2*(i//2+1),len(literals)):
            both = impose(first,*literals[j])
            if both is None or any(shell(both,page) is None for page in pages):
                implications[i] |= 1<<(j^1)
                implications[j] |= 1<<(i^1)
    for k in range(len(literals)):
        for i,row in enumerate(implications):
            if row>>k&1:
                implications[i] |= implications[k]
    return not any(row>>(i^1)&1 and implications[i^1]>>i&1
                   for i,row in enumerate(implications))


def residual(rows,pages):
    """Simplify the two forbidden alternations of each pair by forced precedences."""
    while True:
        start = rows
        clauses = [[] for _ in pages]
        for p,page in enumerate(pages):
            for (a,b),(c,d) in combinations(page,2):
                for seq in ((a,c,b,d),(c,a,d,b)):
                    # This increasing four-term sequence is forbidden.
                    lits = tuple((y,x) for x,y in zip(seq,seq[1:]))
                    if any(rows[x]>>y&1 for x,y in lits):
                        continue
                    live = tuple((x,y) for x,y in lits if not rows[y]>>x&1)
                    if not live:
                        return None,None
                    if len(live)==1:
                        rows = impose(rows,*live[0])
                    else:
                        clauses[p].append(live)
        if rows==start:
            return rows,clauses


def cover_at_most(edges,k):
    pending = [(edges,())]
    while pending:
        left,picked = pending.pop()
        if not left:
            return picked
        if len(picked)<k:
            for v in left[0]:
                pending.append(([edge for edge in left if v not in edge],picked+(v,)))
    return None


def cover_solve(n,labels):
    """Search orientations of a minimum cover leaving one entire matching free."""
    rows,pages = model(n,labels)
    if rows is None:
        return None
    rows,clauses = residual(rows,pages)
    if rows is None:
        return None
    graphs = []
    for f in range(4):
        edges = set()
        for p,group in enumerate(clauses):
            if p!=f:
                for clause in group:
                    variables = sorted(tuple(sorted(lit)) for lit in clause)
                    edges.update(combinations(variables,2))
        graphs.append(sorted(edges))
    budget = 0
    while True:
        for f,edges in enumerate(graphs):
            cover = cover_at_most(edges,budget)
            if cover is not None:
                break
        else:
            budget += 1
            continue
        break
    from itertools import product
    other = [c for p,group in enumerate(clauses) if p!=f for c in group]
    for choices in product((False,True),repeat=len(cover)):
        current = rows
        for (x,y),forward in zip(cover,choices):
            current = impose(current,x,y) if forward else impose(current,y,x)
            if current is None:
                break
        if current is None:
            continue
        for clause in other:
            if any(current[x]>>y&1 for x,y in clause):
                continue
            remaining = [(x,y) for x,y in clause if not current[y]>>x&1]
            if not remaining:
                current = None
                break
            assert len(remaining)==1
            current = impose(current,*remaining[0])
        if current is not None:
            result = shell(current,pages[f])
            if result is not None:
                return result
    return None
