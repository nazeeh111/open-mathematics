"""Exact strict lower facets and gluing weights."""
from fractions import Fraction as Q
from layers import det,face_owners,opposite
from pathlib import Path


def data():
    def labels(word):
        return tuple(ord(v)-97 for v in word)
    lines = Path(__file__).with_name('regular.txt').read_text().splitlines()
    heights = list(map(Q,lines[0].split()))
    meshes = [list(map(labels,lines[i].split())) for i in (1,5,6,2)]
    moves = [tuple(map(labels,r.split())) for r in lines[3:5]]
    return heights,meshes,moves


def inequalities(points,cells,full=False):
    if full:
        pairs = ((t,v) for t in cells for v in range(len(points)) if v not in t)
    else:
        owners = face_owners(cells)
        pairs = ((row[0],opposite(row[1],f)) for f,row in owners.items() if len(row)==2)
    for t,v in pairs:
        d = det(points,t)
        assert d
        sign = 1 if d>0 else -1
        expr = [(v,abs(d)*points[v][3])]
        for j,u in enumerate(t):
            e = det(points,t[:j]+(v,)+t[j+1:])
            expr.append((u,-sign*e*points[u][3]))
        yield expr


def evaluate(w,expr):
    return sum(w[i]*a for i,a in expr)


def regular(points,cells,w,full=False):
    return all(evaluate(w,expr)>0 for expr in inequalities(points,cells,full))


def circuits(n):
    """The two five-site supports per block and their private sites h,g."""
    assert n%14==0
    for offset in range(0,n,14):
        for word in ('dhlmn','cgklm'):
            W = tuple(offset+ord(s)-97 for s in word)
            yield W,W[1]


def balance(points,w):
    result = list(w)
    for W,v in circuits(len(points)):
        coefficients = {u:(-1)**j*points[u][3]*det(points,W[:j]+W[j+1:])
                        for j,u in enumerate(W)}
        result[v] -= Q(sum(result[u]*a for u,a in coefficients.items()),coefficients[v])
    return result


def coarse(points,cells,w,full=False,supports=None):
    """Flat within each bipyramid, strictly convex at all other interfaces."""
    if supports is None:
        supports={frozenset(W) for W,_ in circuits(len(points))}
    for expr in inequalities(points,cells,full):
        val=evaluate(w,expr)
        if frozenset(u for u,a in expr) in supports:
            if val!=0:
                return False
        elif val<=0:
            return False
    return True


def refine(points,cells,w,settings):
    """Increasing h or g selects the two-cell side of its own flip."""
    variation = [Q(0) for _ in points]
    for j,(W,v) in enumerate(circuits(len(points))):
        variation[v]=1 if (settings[j//2]>>(j%2))&1 else -1
    scale = Q(1)
    for expr in inequalities(points,cells):
        a,b = evaluate(w,expr), evaluate(variation,expr)
        assert a>0 or (a==0 and b>0)
        if b<0:
            scale=min(scale,Q(a,-2*b))
    lift=[x+scale*y for x,y in zip(w,variation)]
    assert regular(points,cells,lift)
    return lift


def combine(points,cells,lower,upper):
    w = balance(points,lower+upper)
    base = [max(0,Q(16*z-36*d+x-3*y,d)) for x,y,z,d in points]
    supports={frozenset(W) for W,_ in circuits(len(points))}
    a = Q(1,2)
    for expr in inequalities(points,cells):
        b,h = evaluate(base,expr),evaluate(w,expr)
        if frozenset(u for u,v in expr) in supports:
            assert b==h==0
            continue
        if b<0 or (b==0 and h<=0):
            return None
        if h<0:
            a = min(a, b/(-2*h))
    result = [b+a*h for b,h in zip(base,w)]
    assert coarse(points,cells,result)
    return result
