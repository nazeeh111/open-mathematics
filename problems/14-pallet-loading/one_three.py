"""A filling sum with one long tile above three and below four long sides.

The routine returns the maximum and a tuple of grids. The verifier can
check the grids against the original five integers without trusting the
optimality computation.
"""
from cyclic import Grid, normalized
from farey import BandPlan
from period import fitting_height
from three import _flip, _parts, floor_hull


def _parts_of(a,b,r,total,k):
    """At most five parts, with no loop over the size of a part."""
    return tuple(x for x,n in _parts(floor_hull(b,r,a,total),k,total)
                 for _ in range(n))


def _score(boxes):
    return sum(g.columns*g.rows for g in boxes)


def _lift(boxes,H,a,b):
    """Keep all x positions. Recompute y from the two possible heights."""
    raised = []
    for z in sorted(boxes,key=lambda t:t.y):
        if not z.columns or not z.rows:
            continue
        end = z.x+z.columns*z.w
        y = max((g.y+g.rows*g.h for g in raised
                 if g.x < end and z.x < g.x+g.w*g.columns), default=0)
        height = a if z.w==b else b
        if y+height*z.rows>H:
            raise ArithmeticError("height change failed")
        raised.append(Grid(z.x,y,z.w,height,z.columns,z.rows))
    return tuple(raised)


def _middle(W,H,a,b,e,L,parts):
    """Place two opposite groups with a common vertical row in the middle.

    Temporary heights are 2 and p. The central row has length at most L*b.
    If L is zero, omit it.
    """
    q,r = divmod(W,b)
    m = r//a
    D,p = b//a,2*(b//a)+1
    F = lambda j:(r+j*b)//a
    out = []
    for side in (0,1):
        j,k = parts[2*side:2*side+2]
        w = 0 if side else e-1
        n = q-j-k-L+w
        mu = F(j)+F(k)-F(j+k-w)
        x = n*b+mu*a
        end = x+L*b

        def put(x0,y0,width,height,nx,ny):
            if side:
                x0 = W-x0-nx*width
                y0 = 4*p-1-y0-ny*height
            out.append(Grid(x0,y0,width,height,nx,ny))

        put(0,0,b,2,n,p)
        put(n*b,0,a,p,mu,2)
        put(x,0,b,2,L,2*D if side else D+1)
        put(end,0,a,p,F(j)-mu,1)
        put(W-(k-w)*b,0,b,2,k-w,D)
        put(W-(F(k)-mu)*a,p-1,a,p,F(k)-mu,1)
        put(end,p,b,2,j-w,D)
        if not side and L:
            put(x,p+1,a,p,F(L)-m,1)
    return _lift(out,H,a,b)


def _directed(W,H,a,b):
    q,r = divmod(W,b)
    m,rho = divmod(r,a)
    D = b//a
    p = 2*D+1
    N = (H-b)//a
    c = N-p
    best = ()

    def A(x,y,u,v):
        return Grid(x,y,b,a,u,v)

    def B(x,y,u,v=1):
        return Grid(x,y,a,b,u,v)

    def offer(boxes):
        nonlocal best
        boxes = tuple(z for z in boxes if z is not None and z.rows and z.columns)
        if _score(best)<_score(boxes):
            best = boxes

    def parts(k,t):
        return _parts_of(a,b,r,t,k)

    def F(j):
        return (j*b+r)//a

    def path(k,t):
        return sum(F(i) for i in parts(k,t))

    def regular(widths,rows,positive):
        """Ordinary turns. Rows listed from the top."""
        y,prev = N*a,0
        for i,n in enumerate(rows):
            u = prev+b*widths[i]+r
            yield B(prev,y,F(widths[i]))
            y -= n*a
            z = u-r+(i>=positive)*b
            yield A(0,y,z//b,n)
            yield A(u,y+b,(W-u)//b,n)
            prev = z
        yield B(prev,y,(W-prev)//a)
        yield A(0,0,q,y//a)

    def triple(widths,base,extra):
        """A positive turn with an empty middle part and its optional tail."""
        i,j = widths[:2]
        left = i*b
        yield A(0,base,left//b,p)
        yield A(left+extra,base+b,(W-left-extra)//b,p)
        yield B(0,base+p*a,(left+extra)//a)
        yield B(left,base+b,extra//a)
        yield B(left,base,(j*b+extra)//a)
        if len(widths)==3:
            t = left+j*b
            yield A(0,0,t//b+1,c)
            yield A(t+r,b,(W-t-r)//b,c)
            yield B(t+b,0,(W-t-b)//a)

    def backward(widths,extra,tail):
        """Three backward turns, a double stack at the wall, optional turn."""
        back = a-extra%a
        cut = W-extra-back
        y,prev = N*a,0
        for j,n in zip(widths,(D,D,1)):
            z = prev+j*b
            yield B(prev,y,(z-back-prev)//a)
            y -= n*a
            yield A(0,y,z//b,n)
            yield A(z-back,y+b,(cut-z+back)//b,n)
            prev = z
        yield B(cut,y+b,(W-cut)//a,2)
        if tail:
            z = prev+widths[3]*b
            yield B(prev,y,F(widths[3]))
            yield A(0,0,z//b+1,c)
            yield A(z+r,b,(W-z-r)//b,c)
            yield B(z+b,0,F(widths[4]))
        else:
            yield B(prev,0,(W-prev)//a)

    def fixed_rows(j):
        return [max(0,min(D,N-i*D)) for i in range(j)]

    # Two and three turns, including the corrections to the horizontal count.
    offer(regular(parts(3,q-1),[D+1,D],1))
    offer(regular(parts(4,q-2),[D+1,D,c],1))
    offer(regular(parts(4,q-3),fixed_rows(3),0))
    if c==D and q>=4:
        offer(regular(parts(5,q-4),fixed_rows(4),0))

    if c:
        offer(regular(parts(3,q),[D+1,D+1],2))
        offer(regular(parts(4,q-1),[D+1,D+1,c-1],2))
    else:
        for e in (0,1):
            extra = e*b+r
            offer(triple(_parts_of(a,b,extra,q-e,2),0,extra))
            four = _parts_of(a,b,extra,q-e,4)
            if min(four)>0:
                offer(backward(four,extra,False))

    # The leading correction at three turns.  With a zero part, combine
    # the first two bands.  For q=3 an additional four-term option occurs.
    offer(triple(parts(3,q-1),c*a,r))
    V = path(4,q-1)
    if q==3 and F(1)>D+m:
        plan = BandPlan(W,H,a,b,((2,2,2),(0,2,2)))
        offer(plan.grid_at(i) for i in range(plan.slots))
    if q==5 and c<D and F(1)>D+m:
        w = F(1)
        offer([
            B(4*b,0,w),B(3*b,D*a,D),B(4*b+D*a,b,w-D,2),
            B(2*b,2*D*a,D),B(0,N*a,w),
            A(0,0,2,N),A(2*b,0,1,2*D),A(3*b,0,1,D),
            A(3*b+D*a,b,1,2*D),A(2*b+D*a,b+D*a,1,D),
            A(w*a,b+2*D*a,3,1),A(w*a,b+p*a,4,c)
        ])

    if c==D and q>=5 and _score(best)<q*N+c+V:
        if path(5,q-1)>V+m:
            offer(backward(parts(5,q-1),r,True))
        if _score(best)<q*N+c+V and path(4,q+1)==V+p:
            if F(1)>=2*m+2:
                offer(_middle(W,H,a,b,1,0,parts(4,q+1)))
            elif m==D-1:
                if path(4,q+3)==V+2*p:
                    offer(_middle(W,H,a,b,2,0,parts(4,q+3)))
                elif path(5,q+2)>=V+p+m+D+1:
                    five = parts(5,q+2)
                    offer(_middle(W,H,a,b,1,five[-1]-1,five[:4]))
    return _score(best),best


def one_three(A,B,a,b):
    """Return (upper, grids), or None outside the directed promises."""
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b), fitting_height(H,a,b)
    if a<=2 or min(W,H)<3*b or 2*(b%a)>a:
        return None
    for flip,w,h in ((False,W,H),(True,H,W)):
        if h<4*b and (h-b)%a==0:
            top,plan = _directed(w,h,a,b)
            if flip:
                plan = tuple(map(_flip,plan))
            return top,plan
    return None
