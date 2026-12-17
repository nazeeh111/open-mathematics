"""Exact layouts when H is a multiple of a between 3*b and 4*b."""
from cyclic import Grid, normalized
from period import fitting_height
from strip import _strip
from three import _flip


def _total(boxes):
    return sum(g.columns*g.rows for g in boxes)


def _cycle(a,b,widths,heights):
    """One period of an oppositely ordered cyclic placement."""
    blocks = [Grid(0,0,a,b,w,1) for w in sorted(widths)]
    blocks.extend(Grid(0,0,b,a,1,h) for h in sorted(heights,reverse=True))
    return _place(blocks)


def _place(blocks,shrink=False):
    length = len(blocks)
    cycle = blocks*2
    for i in range(length):
        for j in range(length):
            z = cycle[i+j]
            x = sum(g.w*g.columns for g in cycle[j:j+i])
            y = sum(g.h*g.rows for g in cycle[i:i+j])
            loss = int(shrink and (i,j)==(2,1))
            yield Grid(x,y,z.w,z.h,z.columns-loss,z.rows)


def _split(t,n,D):
    return tuple(max(0,min(D,t-i*D)) for i in range(n))


def _integer_height(W,H,a,b):
    q,r = divmod(W,b)
    N = H//a
    D,lam = divmod(b,a)
    m,rho = divmod(r,a)
    if 3*lam>2*a:
        height = 2*(D+1)*a
        boxes = [Grid(0,0,b,a,q,2*(D+1)),Grid(q*b,0,a,b,r//a,2)]
        for g in _strip(W,H-height,a,b):
            boxes.append(Grid(g.x,g.y+height,g.w,g.h,g.columns,g.rows))
        return tuple(boxes)
    tau = (3*lam+a-1)//a
    p = 3*D+tau
    alpha = N-p

    def V(x,y,w,n):
        return Grid(x,y,a,b,w,n)

    def A(x,y,w,n):
        return Grid(x,y,b,a,w,n)

    def after(z,boxes):
        return (*boxes,A(z*b+r,0,q-z,N))

    if tau==2 and 2*lam<a:
        eta = (rho+lam>=a)
        j = int(eta)
        F = (j*b+r)//a
        first = after(j,[V(0,0,F,3),A(0,3*b,j,alpha)])
        if not eta:
            second = after(1,[V(0,0,m,2),V(b,H-2*b,m,2),
                              A(r,0,1,D+1+alpha),A(0,2*b,1,D+1+alpha)])
        else:
            second = after(3,_cycle(a,b,_split(F,2,D),
                                       _split(D+1+alpha,2,D)))
        return max((first,second),key=_total)

    def capacity(j):
        return (j*b+r)//a

    j = max(range(3),key=lambda i:3*capacity(i)-p*i)
    F = capacity(j)
    first = after(j,[V(0,0,F,3),A(0,3*b,j,alpha)])
    if F<=(j+1)*D:
        base = H-(j+1)*b-alpha*a
        blocks = _cycle(a,b,_split(F,j+1,D),(alpha,))
        second = after(j+1,[V(0,0,F,2-j),A(F*a,0,1,(2-j)*p//3),
                            *(Grid(g.x,g.y+base,g.w,g.h,g.columns,g.rows)
                              for g in blocks)])
    elif j==1:
        # The low and high row capacities agree for two pairs of layers.
        # Use the direct two-stack formula with high entries 2,2,0,0.
        second = after(3,_stacks(3*b+r,a,b,alpha,2))
    elif j==2:
        if q>=5 and capacity(5)==6*D+3:
            second = after(5,_stacks(5*b+r,a,b,alpha,3))
        else:
            B = V(0,0,D,1)
            blocks = (B,B,A(0,0,1,alpha),V(0,0,D+1,1))
            second = after(3,_place(blocks,shrink=True))
    else:
        raise ArithmeticError("unexpected column capacity")
    return max((first,second),key=_total)


def _stacks(W,a,b,alpha,j):
    """Four high layers with entries (j,j,0,0), no reserved columns."""
    from farey import BandPlan
    plan = BandPlan(W,3*b+alpha*a,a,b,((0,j,2),(0,0,2)))
    return tuple(g for i in range(plan.slots) if (g:=plan.grid_at(i)))


def integer_height(A,B,a,b):
    """A tuple of grids on the compacted board, or None outside the domain."""
    W,H,a,b,_ = normalized(A,B,a,b,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b), fitting_height(H,a,b)
    if a<=2 or min(W,H)<3*b:
        return None
    for flip,X,Y in ((False,W,H),(True,H,W)):
        if 3*b<=Y<4*b and Y%a==0:
            boxes = _integer_height(X,Y,a,b)
            return tuple(_flip(t) if flip else t for t in boxes if t.columns and t.rows)
    return None
