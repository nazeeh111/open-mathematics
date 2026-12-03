"""Finite-state search for layer orders with bounded deviations in fixed bands."""
from itertools import permutations, product

from strip_join import hinges


def schedule(n, labels):
    if n < 1 or len(labels) != 5*n-3 or set(labels)-{'0','1'}:
        raise ValueError("expected a positive width and 5n-3 binary labels")
    columns = [[] for _ in range(n)]
    for (a,b,page),bit in zip(hinges(3,n),labels):
        r,c = divmod(a,n)
        s,d = divmod(b,n)
        edge = ((r,c-d),(s,0))
        if int(bit) ^ ((r+c)%2):
            edge = edge[::-1]
        columns[d].append((*edge,page))
    return columns


def coord(tag, column):
    band, offset, tie = tag
    return (band, (column if band%2==0 else -column)+offset, tie)


def cross(e, f):
    a,b,p = e
    c,d,q = f
    return p==q and (a<c<b<d or c<a<d<b)


def advance(state, tags, specs, radius):
    """Accept one annotated column and retain its finite continuation state."""
    history, remote = state
    points = [coord(t,0) for t in tags]
    if len(set(points)) < 3:
        return None
    previous = history[-1][0] if history else ()
    edges = []
    for x,y,page in specs:
        def endpoint(port):
            row,delta = port
            return ((tags if delta==0 else previous)[row],delta)
        edges.append((endpoint(x),endpoint(y),page))

    def at(edge,origin):
        (a,c),(b,d),page = edge
        return (coord(a,origin+c),coord(b,origin+d),page)

    current = [at(e,0) for e in edges]
    if any(a>=b for a,b,_ in current) or any(cross(e,f) for e in current for f in current):
        return None
    for age,(old_tags,old_edges) in enumerate(reversed(history),1):
        if any(coord(t,-age) in points for t in old_tags):
            return None
        if any(cross(at(e,-age),f) for e in old_edges for f in current):
            return None
    # Every old endpoint on a common band strictly precedes all current
    # endpoints on an increasing band and follows them on a decreasing band.
    def distant(band):
        return (band, radius+3 if band%2 else -radius-3, 0)
    for a,b,page in remote:
        if any(cross((distant(a),distant(b),page),f) for f in current):
            return None
    updated = history + ((tuple(tags),tuple(edges)),)
    if len(updated)>radius+1:
        _, retired = updated[0]
        remote = remote.union((a[0],b[0],p) for (a,_),(b,_),p in retired)
        updated = updated[1:]
    return updated,remote


def recognize(n,labels,bands=58,radius=6):
    """Literal subset search. The theorem's constants make full tables enormous."""
    if bands<1 or radius<0:
        raise ValueError("invalid band parameters")
    alphabet = tuple(product(range(bands),range(radius+1),range(3*(radius+1))))
    states = {((),frozenset())}
    for specs in schedule(n,labels):
        following = set()
        for tags in permutations(alphabet,3):
            for state in states:
                updated = advance(state,tags,specs,radius)
                if updated is not None:
                    following.add(updated)
        states = following
        if not states:
            return False
    return bool(states)
