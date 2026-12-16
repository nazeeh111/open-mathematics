"""The exact 2 by odd b theorem, including the two families of exceptions."""
from cyclic import Grid, footprint, normalized, verify_grids
from strip import strip_grids


def _shape(A,B,a,b):
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    if a!=2 or b%2!=1:
        raise ValueError("expected normalized tile sides 2 and odd b>=3")
    return W,H,b


def two_maximum(A,B,a,b):
    W,H,b = _shape(A,B,a,b)
    W,H = max(W,H),min(W,H)
    if H<2*b:
        return sum(g.columns*g.rows for g in strip_grids(W,H,2,b)) if H>0 else 0
    q,c = W//b+1,b-W%b
    s,e = H//b+1,b-H%b
    extra = (s==3 and c%2==e%2==0 and c+e<b
             and (q==4 or (q==3 and c+e<b-1)))
    return (W*H-footprint(W,H,2,b))//(2*b) - int(extra)


def _flip(gs):
    return [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in gs]


def _build(W,H,b):
    """Assume W>=H>=2b. The calls below use disjoint rectangular regions."""
    grids = []

    def grid(x,y,w,h,u,v):
        if min(w,h) < 0 or w%u or h%v:
            raise ArithmeticError("invalid grid dimensions")
        if w and h:
            grids.append(Grid(x,y,u,v,w//u,h//v))

    def full(x,y,w,h):
        if w%b==0 and h%2==0:
            grid(x,y,w,h,b,2)
        elif w%2==0 and h%b==0:
            grid(x,y,w,h,2,b)
        else:
            raise ArithmeticError("misaligned arm")

    def corner(W,H):
        # Right strip and all paired b columns fill except possibly a b-by-1 gap.
        m = W%b
        grid(W-m,0,m,H-H%b,2,b)
        paired = W-m-(W//b%2)*b
        if H%2:
            grid(0,0,paired,b,2,b)
            grid(0,b,paired,H-b,b,2)
        else:
            grid(0,0,paired,H,b,2)
        grid(paired,0,W-m-paired,H-H%2,b,2)

    def trim(W,H,take_right,take_top):
        # Choose the order that loses at most b on the two exterior strips.
        if take_right and take_top and H%2 and W%2==0:
            grid(0,H-b,W,b,2,b)
            H -= b
            take_top = False
        if take_right:
            grid(W-b,0,b,H-H%2,b,2)
            W -= b
        if take_top:
            grid(0,H-b,W-W%2,b,2,b)
            H -= b
        return W,H

    def frame(W,H,l,d,c,e):
        full(0,0,l+c,d)
        full(l+c,0,W-l-c,d+e)
        full(l,d+e,W-l,H-d-e)
        full(0,d,l,H-d)

    q,r = divmod(W,b)
    s,t = divmod(H,b)
    Q,S,c,e = q+1,s+1,b-r,b-t
    if r+t<=b or (Q==S==3 and c%2==e%2==0 and c+e==b-1):
        if r%2==0:
            corner(W,H)
        elif t%2==0:
            corner(H,W)
            grids = _flip(grids)
        else:
            W,H = trim(W,H,q%2,s%2)
            frame(W,H,b,b,r,t)
        return grids

    # With Q=S=3 and just one odd deficit, put it on the width axis.
    transpose = Q==S==3 and c%2==0 and e%2==1
    if transpose:
        W,H,c,e = H,W,e,c
    if S>=4 or e%2==1:
        W,H = trim(W,H,Q%2,S%2)
        frame(W,H,(1 if c%2 else 2)*b-c,(1 if e%2 else 2)*b-e,c,e)
    else:
        if c%2 or Q==3:
            j1,j2 = 1,1
        else:
            j1,j2 = 2,(1 if Q==4 else 2)
        x1,x2 = b*j1-c,b*(j1+j2)-c
        h1,h2 = b-1,b-e+1
        for x,end,z in ((0,x1,0),(x1+c,x2,h1),(x2+c,W,h1+h2)):
            grid(x,z,end-x-(end-x)%2,b,2,b)
        for x,z,h in ((x1,0,h1),(x2,h1,h2)):
            grid(0,z+b,x+c,h,b,2)
            grid(x,z,W-x,h,b,2)
    return _flip(grids) if transpose else grids


def two_grids(A,B,a,b):
    """Construct, then check without expansion against the original dimensions."""
    W,H,d = _shape(A,B,a,b)
    n = two_maximum(A,B,a,b)
    if not n:
        return []
    if min(W,H)<2*d:
        grids = strip_grids(A,B,a,b)
    elif W>=H:
        grids = _build(W,H,d)
    else:
        grids = _flip(_build(H,W,d))
    if (sum(g.rows*g.columns for g in grids)!=n
            or not verify_grids(A,B,a,b,n,grids)):
        raise ArithmeticError("layout did not realize the predicted optimum")
    return grids
