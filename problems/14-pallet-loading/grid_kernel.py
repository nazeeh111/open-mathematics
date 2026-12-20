"""Finite templates for the best layout with at most k homogeneous grids.

The number of candidates depends on the shorter normalized tile side a
and on k, without dependence on b, W or H. Exhaustive optimization is
intended for small parameters. Compression and replay take polynomial
time in the input and the number of grids even for very large parameters.
"""
from itertools import product
from math import gcd

from cyclic import Grid, normalized, verify_grids
from stretch import Seed, _coordinate
from three import floor_hull


def _ends(width, grids, turn):
    cuts = {0, width}
    for g in grids:
        x, length = (g.y, g.h*g.rows) if turn else (g.x, g.w*g.columns)
        cuts.update((x, x+length))
    return sorted(cuts)


def _positive_mod(z, m):
    return (z-1) % m + 1


def _period_map(points, p):
    """Retain 1 through p units between consecutive grid boundaries."""
    values = {0: 0}
    for l, r in zip(points, points[1:]):
        values[r] = values[l] + _positive_mod(r-l, p)
    return values


def _residues(short, a, b):
    ends = sorted({x % b for x in short.values()} | {b})
    sizes = [_positive_mod(r-l, a) for l, r in zip(ends, ends[1:])]
    return ends, sizes


def _contract_axis(short, parts, a, b, B):
    ends, sizes = parts
    remaining = B-sum(sizes)
    pos = {0: 0}
    for l, r, size in zip(ends, ends[1:], sizes):
        inc = min(remaining, r-l-size)
        remaining -= inc
        pos[r] = pos[l] + size + inc
    if remaining or pos[b] != B or (B-b) % a:
        raise ArithmeticError("incompatible common period")
    return {x: t//b*B + pos[t % b] for x, t in short.items()}


def _map(grids, x, y, a, b):
    for t in grids:
        w, h = (a,b) if t.w == a else (b,a)
        cols, dx = divmod(x[t.x+t.columns*t.w]-x[t.x], w)
        rows, dy = divmod(y[t.y+t.rows*t.h]-y[t.y], h)
        if dx or dy or min(cols,rows) < 1:
            raise ArithmeticError("not a whole grid")
        yield Grid(x[t.x],y[t.y],w,h,cols,rows)


def compress(A, B, side1, side2, grids):
    """Replace any valid nonempty list of grids by a bounded template.

    The template itself packs a smaller instance. Expanding it back may
    improve the count, since the allocation of the removed lengths is
    optimized afresh. No grid or period is traversed tile by tile.
    """
    W, H, a, b, _ = normalized(A,B,side1,side2,1)
    a,b = sorted((a,b))
    if a == b or type(grids) is not tuple or not verify_grids(A,B,side1,side2,1,grids):
        raise ValueError("expected valid normalized grids and two distinct tile sides")
    sx = _period_map(_ends(W,grids,False), a*b)
    sy = _period_map(_ends(H,grids,True), a*b)
    rx, ry = _residues(sx,a,b), _residues(sy,a,b)
    d = max(a+_positive_mod(b,a), sum(rx[1]), sum(ry[1]))
    x = _contract_axis(sx,rx,a,b,d)
    y = _contract_axis(sy,ry,a,b,d)
    z = Seed(x[W],y[H],a,d,tuple(_map(grids,x,y,a,d)))
    if not _valid(z,a,len(grids)):
        raise ArithmeticError("inconsistent template")
    return z


def _valid(z, a, k):
    # Unlike a seed for adding full strips, the endpoints need not be
    # filling sums. Expansion will lengthen existing elementary intervals.
    if type(z) is not Seed or type(z.grids) is not tuple or not 1 <= len(z.grids) <= k:
        return False
    if not all(type(x) is int and x > 0 for x in (z.W,z.H,z.a,z.b)):
        return False
    cap = (2*k+1)*a*z.b
    return (z.a == a and a < z.b <= (2*k+2)*a and gcd(a,z.b) == 1
            and max(z.W,z.H) <= cap
            and verify_grids(z.W,z.H,a,z.b,1,z.grids))


def _injections(old, new, b, d, ends):
    extra = (new//d-old//b)*d
    if extra:
        return [({x: extra if x>l else 0 for x in ends}) for l in ends[:-1]]
    return [{x: 0 for x in ends}]


def _concentrate(old, new, a, b, d, ends, inc, weights):
    image = _coordinate(old,new,a,b,d,weights)
    if image is None:
        return None
    return {x: image(x)+inc[x] for x in ends}


def _expand(W,H,a,d,z):
    b = z.b
    if d < b or (d-b) % a:
        return None
    for old, new in ((z.W,W),(z.H,H)):
        q,r = divmod(old,b)
        Q,R = divmod(new,d)
        if Q < q or (Q-q) % a or R < r or (R-r) % a or d-R < b-r or (r == 0 < R):
            return None
    xs, ys = _ends(z.W,z.grids,False), _ends(z.H,z.grids,True)
    dx = _injections(z.W,W,b,d,xs)
    dy = _injections(z.H,H,b,d,ys)
    best, score = None, 0
    for sx,sy in product(dx,dy):
        # Long dimensions do not depend on the choice of marked residues.
        # Include the known extra periods before maximizing the other side.
        wx = [(g.x,g.w*g.columns,g.rows+(sy[g.y+g.h*g.rows]-sy[g.y])//d)
              for g in z.grids if g.w == a]
        wy = [(g.y,g.h*g.rows,g.columns+(sx[g.x+g.w*g.columns]-sx[g.x])//d)
              for g in z.grids if g.h == a]
        x = _concentrate(z.W,W,a,b,d,xs,sx,wx)
        y = _concentrate(z.H,H,a,b,d,ys,sy,wy)
        if x is None or y is None:
            return None
        grids = tuple(_map(z.grids,x,y,a,d))
        n = sum(g.columns*g.rows for g in grids)
        if n > score:
            best, score = grids,n
    return best


def expand(A, B, side1, side2, template, k):
    """Best expansion of this one template, or None if it does not apply."""
    W,H,u,v,_ = normalized(A,B,side1,side2,1)
    a,b = sorted((u,v))
    if type(k) is not int or k < 1 or not _valid(template,a,k):
        raise ValueError("invalid template")
    out = _expand(W,H,a,b,template)
    if out is not None and not verify_grids(A,B,side1,side2,1,out):
        raise ArithmeticError("invalid expansion")
    return out


def check(A,B,side1,side2,n,template,k):
    """Certify at least n tiles, allowing surplus in the k grids.

    This uses the template conditions, independent of Seed.valid(). A
    template with an unfillable wall can still expand inside existing gaps.
    """
    try:
        out = expand(A,B,side1,side2,template,k)
        return out is not None and verify_grids(A,B,side1,side2,n,out)
    except ValueError:
        return False


def _walls(z, a, b, d, k):
    Q,R = divmod(z,d)
    for q in range(Q % a, min(Q,(2*k+1)*a)+1, a):
        for r in range(R % a,min(b-1,R)+1,a):
            if b-r <= d-R and not (not r and R) and 0 < q*b+r <= (2*k+1)*a*b:
                yield q*b+r


def _pool(a,b,W,H):
    # Do not convert a range with a binary endpoint to a tuple.
    for u,v in ((a,b),(b,a)):
        for x in range(W-u+1):
            for y in range(H-v+1):
                for c in range(1,(W-x)//u+1):
                    for r in range(1,(H-y)//v+1):
                        yield Grid(x,y,u,v,c,r)


def _templates(w,h,a,b,k):
    # Iterative ordered combinations, pruning overlaps as they arise.
    stack = [enumerate(_pool(a,b,w,h))]
    chosen = []
    ids = []
    while stack:
        item = next(stack[-1],None)
        if item is None:
            stack.pop()
            if chosen:
                chosen.pop()
                ids.pop()
            continue
        i,g = item
        if ids and i<=ids[-1]:
            continue
        grids = (*chosen,g)
        if not verify_grids(w,h,a,b,1,grids):
            continue
        yield grids
        if len(grids)<k:
            chosen.append(g)
            ids.append(i)
            stack.append(enumerate(_pool(a,b,w,h)))


def _two(W,H,a,b):
    # A vertical or horizontal cut separates any pair. In different
    # orientations the two column counts optimize a linear form on this hull.
    for turn,w,h in ((False,W,H),(True,H,W)):
        for i,j in floor_hull(-b,w,a,w//b):
            grids = (Grid(0,0,b,a,i,h//a),Grid(i*b,0,a,b,j,h//b))
            grids = tuple(g for g in grids if g.columns and g.rows)
            if turn:
                grids = tuple(Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in grids)
            yield grids


def best_k(A,B,side1,side2,k):
    """Exhaust the finite normal form. Exponential in k log(2ak).

    For at most two grids or unit squares use direct formulas. On large inputs
    prefer check() with a supplied template.
    """
    W,H,u,v,_ = normalized(A,B,side1,side2,1)
    if type(k) is not int or k < 0:
        raise ValueError("requires a nonnegative grid cap")
    a,d = sorted((u,v))
    if not k or min(W,H)<a or max(W,H)<d:
        return ()
    best = ()
    score = 0
    for x,y in ((a,d),(d,a)):
        n = (W//x)*(H//y)
        if n>score:
            best, score = (Grid(0,0,x,y,W//x,H//y),),n
    top = W*H//(a*d)
    if k==1 or score==top:
        return best
    for out in _two(W,H,a,d):
        n = sum(g.columns*g.rows for g in out)
        if n>score:
            best,score = out,n
    if k==2 or score==top:
        return best
    for b in range(a+_positive_mod(d,a), min((2*k+2)*a,d)+1, a):
        for w in _walls(W,a,b,d,k):
            for h in _walls(H,a,b,d,k):
                for grids in _templates(w,h,a,b,k):
                    if len(grids)<3:
                        continue
                    out = _expand(W,H,a,d,Seed(w,h,a,b,grids))
                    if out is None:
                        continue
                    n = sum(g.columns*g.rows for g in out)
                    if n>score:
                        if not verify_grids(A,B,side1,side2,n,out):
                            raise ArithmeticError("invalid template enumeration")
                        best,score = out,n
                        if score == top:
                            return best
    return best
