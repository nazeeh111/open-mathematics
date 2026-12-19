"""Three forced vacancies in both sharpness families.

A phase count rules out the area floor. Twelve or fourteen rectangular
grids certify the next count. Inputs use the original, unscaled units.
"""
from cyclic import Grid, normalized, verify_grids


def _params(A,B,u,v):
    w,h,x,y,_=normalized(A,B,u,v,1)
    a,b=sorted((x,y))
    if a<5 or b<=a or b%a!=1:
        return None
    for W,H,flip in ((w,h,False),(h,w,True)):
        q,r=divmod(W,b)
        if q<3*a-4 or (q+4)%a:
            continue
        if r==3 and H==(3*a-4)*b+1:
            return W,H,a,b,flip,False
        if r==1 and H==(3*a-4)*b+3:
            return W,H,a,b,flip,True
    return None


def sharp_maximum(A,B,u,v):
    s=_params(A,B,u,v)
    if s is None:
        return None
    W,H,a,b,_,_=s
    return (W*H-3)//(a*b)-1


def _basic(W,a,b):
    U=(a-1)*b+1
    P=U-1
    R=(a-2)*b
    i,j,l,m=(a-1)*b,(2*a-4)*b+1,(3*a-6)*b+4,(3*a-5)*b+4
    out=[]

    def run(x,y,end,h,d,e):
        cols,r=divmod(end-x,d)
        rows,s=divmod(h,e)
        if min(cols,rows)<0 or r or s:
            raise ArithmeticError("misaligned run")
        if cols and rows:
            out.append(Grid(x,y,d,e,cols,rows))

    run(0,0,i,U,b,a)
    run(i+1,R,j,U,b,a)
    run(j+3,R+P,l,a,b,a)
    run(j+3,R+P+a,m,U-a,b,a)
    run(l-1,R,W,a,b,a)
    run(m-1,R+a,W,U-a,b,a)
    run(0,U,i+1,R,a,b)
    run(i,0,W,R,a,b)
    run(0,U+R,j+3,P,a,b)
    run(j,R,l-1,P,a,b)
    run(l,R+a,m-1,P,a,b)
    run(m,R+U,W,P,a,b)
    return out


def _transpose(g):
    return [Grid(z.y,z.x,z.h,z.w,z.rows,z.columns) for z in g]


def sharp_grids(A,B,u,v):
    s=_params(A,B,u,v)
    if s is None:
        raise ValueError("outside the three-vacancy families")
    W,H,a,b,flip,twin=s
    if twin:
        out=_transpose(_basic(H,a,b))
        x=(3*a-4)*b+1
        if W>x:
            rows=b-3*((b-1)//a)
            out.extend([Grid(x,0,b,a,(W-x)//b,rows),
                        Grid(x,rows*a,a,b,(W-x)//a,2*a-1)])
    else:
        out=_basic(W,a,b)
    if flip:
        out=_transpose(out)
    n=sharp_maximum(A,B,u,v)
    if (len(out)>14 or sum(g.columns*g.rows for g in out)!=n or
            not verify_grids(A,B,u,v,n,out)):
        raise ArithmeticError("invalid sharpness packing")
    return tuple(out)
