"""Finite replay of the two sweeps in the bound by long-side ratios.

This constructive audit takes individual integer tiles, each written as a
1-by-1 Grid. The NP verifier takes only the resulting grids. Indexing the tiles
of an existing packing is never part of certificate verification.
"""
from collections import defaultdict
from dataclasses import replace

from cyclic import Grid, verify_grids


def compact(tiles):
    """Longest incoming chain lengths using one true separation per pair."""
    edges = [defaultdict(list),defaultdict(list)]
    for i,v in enumerate(tiles):
        for j in range(i):
            u = tiles[j]
            if u.x + u.w <= v.x:
                edges[0][i].append(j)
            elif v.x + v.w <= u.x:
                edges[0][j].append(i)
            elif u.y + u.h <= v.y:
                edges[1][i].append(j)
            elif v.y + v.h <= u.y:
                edges[1][j].append(i)
            else:
                raise ValueError("overlapping input")
    out = list(tiles)
    for axis,pred in enumerate(edges):
        pos,extent = ("x","w") if not axis else ("y","h")
        for i in sorted(range(len(tiles)),key=lambda i: getattr(tiles[i],pos)):
            value = max((getattr(out[j],pos)+getattr(out[j],extent)
                         for j in pred[i]),default=0)
            out[i] = replace(out[i],**{pos:value})
    return out


def sample(W,H,a,b,tiles):
    """Best residue class of unit rows. Only horizontal endpoints matter."""
    vertical = sum(t.h==b for t in tiles)
    changes = defaultdict(int)
    changes[0] = changes[H%b] = 0
    active = 0
    for t in tiles:
        if t.w == b:
            start,end = t.y%b,(t.y+a)%b
            changes[start] += 1
            changes[end] -= 1
            active += start>end
    best = None
    for z in sorted(changes):
        active += changes[z]
        loss = W*(H//b + (z<H%b)) - a*vertical - b*active
        if best is None or (loss,z)<best:
            best = loss,z
    return best


def runs_at(t,a,b,tiles):
    by_row = defaultdict(list)
    for i,v in enumerate(tiles):
        if v.h==b:
            by_row[v.y+(t-v.y)%b].append(i)
    runs = []
    for y in sorted(by_row):
        prev = None
        for i in sorted(by_row[y],key=lambda i: tiles[i].x):
            x = tiles[i].x
            if prev != x:
                runs.append((x,[]))
            runs[-1][1].append(i)
            prev = x+a
    return [(x,x+a*len(ids),ids) for x,ids in runs]


def sweep(W,H,a,b,tiles):
    _,t = sample(W,H,a,b,tiles)
    runs = runs_at(t,a,b,tiles)
    cuts = {0,b,W%b}
    for x,end,_ in runs:
        cuts.update((x%b,end%b))
    cuts = sorted(cuts)
    result = list(tiles)
    moved = 0
    # A smaller exact track count per slab works as well as the global q bound.
    for l,r in zip(cuts,cuts[1:]):
        count = (W+b-1-l)//b
        if r-l < 2+count*((H//b)*a+1):
            continue
        z = l
        for j in range(count):
            base = j*b
            live = []
            for x,end,ids in runs:
                if x <= base+l < end:
                    lo = (base+l-x)//a
                    hi = (base+r-1-x)//a
                    live.append((x,ids,lo,hi,tiles[ids[lo]].y,tiles[ids[hi]].y))
            order = ([g for g in live if g[4]>=g[5]] +
                     [g for g in reversed(live) if g[4]<g[5]])
            for x,ids,lo,hi,y0,y1 in order:
                if y0 != y1:
                    z += a - (base+z-x)%a
                    if z>=r:
                        raise ArithmeticError("missed slot boundary")
                for k in range(lo,hi+1):
                    i = ids[k]
                    if tiles[i].x >= base+l:
                        result[i] = replace(tiles[i],y=y0 if tiles[i].x<base+z else y1)
            z += 1
            for i,h in enumerate(tiles):
                if h.w==b and base+l < h.x < base+r:
                    result[i] = replace(h,x=base+z)
                    moved += 1
    return result,moved


def transpose(tiles):
    return [Grid(t.y,t.x,t.h,t.w,1,1) for t in tiles]


def compress(W,H,a,b,tiles):
    if not 0<a<b<=min(W,H) or not tiles:
        raise ValueError("expected a<b and both directions available")
    n = len(tiles)
    if (not all(t.rows==t.columns==1 for t in tiles) or
            not verify_grids(W,H,a,b,n,tiles)):
        raise ValueError("expected a normalized individual tile list")
    first,shift_x = sweep(W,H,a,b,compact(tiles))
    second,shift_y = sweep(H,W,a,b,transpose(first))
    out = []
    grouped = defaultdict(list)
    for g in transpose(second):
        grouped[g.w,g.y if g.h==b else g.x].append(g)
    for (w,_),bunch in grouped.items():
        vertical = w==a
        axis = (lambda g:g.x) if vertical else (lambda g:g.y)
        prev = None
        for t in sorted(bunch,key=axis):
            if axis(t)==prev:
                g = out[-1]
                out[-1] = replace(g,columns=g.columns+vertical,rows=g.rows+(not vertical))
            else:
                out.append(t)
            prev = axis(t)+a
    if not verify_grids(W,H,a,b,n,out):
        raise ArithmeticError("invalid result")
    return out,shift_x,shift_y
