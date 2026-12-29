"""Linear grid bound for several prescribed holes in separated x intervals."""
import wide_masks as wm


def shape(W,H,holes):
    """Return the mask for sorted holes (x,y,width,height), all strictly internal."""
    if type(W) is not int or type(H) is not int or min(W,H)<1:
        raise ValueError("positive integer wall lengths required")
    cuts = [0]
    pieces = []
    for item in holes:
        if not isinstance(item,tuple) or len(item)!=4 or any(type(z) is not int for z in item):
            raise ValueError("integer quadruple expected")
        x,y,w,h = item
        if not cuts[-1]<x<x+w<W or not 0<y<y+h<H:
            raise ValueError("ordered, strictly internal, horizontally separated holes required")
        pieces.extend((((0,H),),((0,y),(y+h,H))))
        cuts.extend((x,x+w))
    return wm.Mask(tuple(cuts+[W]),tuple(pieces+[((0,H),)]))


def _one(H,a,b,gap,left,right):
    x,y,w,h = gap
    p = a*b
    start = x-2080*p-(x-left)%p
    stop = x+w+2080*p+(right-x-w)%p
    mask = wm.Mask((start,x,x+w,stop),
                   (((0,H),),((0,y),(y+h,H)),((0,H),)))
    graph = wm._Graph(mask)
    comp = graph.components[0]
    assert graph.size==13
    for A in wm._Projection(graph,comp,a,b).candidates():
        for B in wm._Projection(graph,comp,b,a).candidates():
            states = wm._place(graph,comp,a,b,A,B)
            if states is not None:
                return states
    return None


def separated(W,H,a,b,holes):
    """Construct a tuple of grids, return None on rejection, or raise OutsideRange."""
    wm._dimensions(a,b)
    holes = tuple(holes)
    mask = shape(W,H,holes)
    if mask.area%(a*b) or not wm._fillable(H,a,b):
        return None
    p = a*b
    if any(v-u<2080*p for u,v in zip(mask.xs,mask.xs[1:])):
        raise wm.OutsideRange("a horizontal distance between cuts is too small")
    cuts = []
    for m in (a,b):
        active = [j for j,(x,y,w,h) in enumerate(holes) if w%m and h%m]
        if len(active)>1:
            raise wm.OutsideRange("more than one active opening at a modulus")
        if not active and W%m and H%m:
            return None
        cuts.append(active[0] if active else len(holes))

    def wall(j):
        u = W%a if j>cuts[0] else 0
        v = W%b if j>cuts[1] else 0
        return u+a*((v-u)*pow(a,-1,b)%b)

    prev = 0
    state = wm._neutral(H,0,a,b)
    grids = []
    for j,gap in enumerate(holes):
        x,y,w,h = gap
        local = _one(H,a,b,gap,wall(j),wall(j+1))
        if local is None:
            return None
        grids.extend(wm._connect(prev,x,0,a,b,state,local[0,1]))
        grids.extend(wm._connect(x,x+w,0,a,b,local[1,0],local[1,1]))
        grids.extend(wm._connect(x,x+w,y+h,a,b,local[2,0],local[2,1]))
        prev,state = x+w,local[3,0]
    grids.extend(wm._connect(prev,W,0,a,b,state,wm._neutral(H,W,a,b)))
    plan = tuple(grids)
    if not wm.verify(mask,a,b,plan):
        raise ArithmeticError("invalid combined tiling")
    return plan
