"""Arithmetic optimum on long compacted strips away from multiples of b.

The verifier uses only integer arithmetic. Explicit grids are available when
the parameter is affordable. The optional exhaustive decision on the rest
of the distance promise is separate from the arithmetic dispatcher.
"""
from dataclasses import replace

from cyclic import Grid, footprint, normalized, verify_grids
from grid_kernel import best_k
from large import BUDGET
from mixed_strip import SearchLimit
from period import fitting_height
from seams import core_width
from signed_bands import Strip, _execute, rule, signed_grids


def _compact(A,B,u,v):
    w,h,x,y,_ = normalized(A,B,u,v,1)
    a,b = sorted((x,y))
    w,h = fitting_height(w,a,b),fitting_height(h,a,b)
    W,H = max(w,h),min(w,h)
    return W,H,a,b,w<h


def _spec(W,H,a,b):
    """Return the reduced board, rule, credit and optimum on that board."""
    if (a<3 or H<b or min(H%b,b-H%b)<a**3 or
            W//b<=2*(a+(H+b-1)//b+8)**18):
        return None
    s = 1 if W%b and W%b+H%b<=b else -1
    t = Strip(W,H,a,b,s)
    beta = t.beta()
    if not beta:
        return None
    m = t.S-beta
    if H<a*b and H-beta*b<b:
        return None
    # Keep at least three if m must be reduced. W has a filling sum.
    periods = max(0,(m-3)//a)
    t = replace(t,H=H-periods*a*b)
    m = t.S-beta
    if t.D==0:
        if not t.H%a or not t.W%a:
            return t,"perfect",periods,t.upper
        return t,"closed",periods,t.upper-int(t.error==0)
    kind = rule(t)
    if kind not in (None,"excluded"):
        return t,kind,periods,t.upper
    if s==-1 and m==2 and beta<a:
        # With zero excess, the failed upper count uses the strict
        # negative product. A closed walk buys the next count down.
        if t.error==0 and (kind!="excluded" or t.D+t.F>=b):
            raise ArithmeticError("missing strict obstruction")
        return t,"closed",periods,t.upper-int(t.error==0)
    raise ArithmeticError("uncovered signed case")


def long_maximum(A,B,u,v):
    """Return the exact optimum under the long-strip tests, else None."""
    W,H,a,b,_ = _compact(A,B,u,v)
    plan = _spec(W,H,a,b)
    if plan is None:
        return None
    _,_,periods,target = plan
    return periods*W+target


def verify_long(A,B,u,v,n):
    """True verifies n copies without generating the shifts or grid list."""
    normalized(A,B,u,v,n)
    ans = long_maximum(A,B,u,v)
    return ans is not None and n<=ans


def _closed(t,beta,target):
    a,b,e = t.a,t.b,t.error or t.a
    r,d = t.W%a,b//a
    score,rem = divmod(beta*r-e-2*t.D,a)
    # Use the shortest run that supplies the required positive motion.
    v = max(1, (max(0,score)*(a-r)+e-1)//e)
    alpha = (t.H-beta*b)//a
    if d<v or alpha<d+v or (t.D and alpha>2*d):
        raise ArithmeticError("bad walk range")
    moves = []
    for i in range(v):
        moves.append((i,i+d+1,e))
        if i+1<v:
            moves.append((i+1,i+d+1,-e))
    moves.extend(((d,d+v,-e),(0,d,-e)))
    if t.D:
        moves.extend(((0,d,-t.D),(d,alpha,-t.D)))
    if rem or score>=beta:
        raise ArithmeticError("bad motion total")
    counts = ([1]*score + [0]*(beta-score) if score>0
              else [score]+[0]*(beta-1))
    need = [a*z-r for z in counts]
    extras = v*e-sum(max(0,x) for x in need)
    if extras<0:
        raise ArithmeticError("insufficient positive moves")
    work = {s:[max(0,s*x) for x in need] for s in (1,-1)}
    for sizes in work.values():
        sizes[0] += extras
    start = {1:0,-1:0}
    out = []
    for lo,hi,shift in moves:
        s = 1 if shift>0 else -1
        amount = abs(shift)
        j = start[s]
        while amount:
            if j>=beta:
                raise ArithmeticError("motion budget")
            val = min(amount,work[s][j])
            if val:
                out.append((a*lo,a*hi,j,s*val))
                amount -= val
                work[s][j] -= val
            if not work[s][j]:
                j += 1
        start[s] = j
    if any(any(seq) for seq in work.values()):
        raise ArithmeticError("unused displacement")
    return _execute(t,beta,out,0,target)


def _horizontal_periods(out,W,y,periods,a,b):
    if not periods:
        return
    j = W*pow(b,-1,a)%a
    i = (W-j*b)//a
    if i<0:
        raise ArithmeticError("no width filling")
    if i:
        out.append(Grid(0,y,a,b,i,a*periods))
    if j:
        out.append(Grid(i*a,y,b,a,j,b*periods))


def long_grids(A,B,u,v,*,max_a=8):
    """Explicit expansion is polynomial in numerical a. Set max_a as needed."""
    W,H,a,b,flip = _compact(A,B,u,v)
    plan = _spec(W,H,a,b)
    if plan is None:
        raise ValueError("outside the arithmetic strip construction")
    if max_a is not None and a>max_a:
        raise SearchLimit("short side above the explicit replay limit")
    t,kind,periods,target = plan
    if kind=="perfect":
        if t.H%a==0:
            out = [Grid(0,0,b,a,W//b,t.H//a)]
        else:
            # W is a multiple of both tile lengths.
            j = t.H*pow(b,-1,a)%a
            i = (t.H-j*b)//a
            out = [Grid(0,0,b,a,W//b,i),Grid(0,i*a,a,b,W//a,j)]
            out = [g for g in out if g.rows]
    elif kind=="closed":
        out = list(_closed(t,t.beta(),target))
    else:
        out = list(signed_grids(t))
    _horizontal_periods(out,W,t.H,periods,a,b)
    if flip:
        out = [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in out]
    n = target+W*periods
    if sum(g.columns*g.rows for g in out)!=n or not verify_grids(A,B,u,v,n,out):
        raise ArithmeticError("grid verification failed")
    return tuple(out)


def away_maximum(A,B,u,v,*,exhaustive=False):
    """Complete on the distance promise if exhaustive=True.

    Only use the explicit grid enumeration if its parameter is affordable.
    An untried search is never a negative answer.
    """
    W,H,a,b,_ = _compact(A,B,u,v)
    if min(H%b,b-H%b)<a**3:
        raise ValueError("the smaller compacted wall is too near a multiple of b")
    if H<b:
        return max((W//b)*(H//a),(W//a)*(H//b))
    if a==1 or H>=4*BUDGET*a*a*b:
        return (W*H-footprint(W,H,a,b))//(a*b)
    if a==2:
        from two import two_maximum
        return two_maximum(W,H,a,b)
    if a==3:
        from side_three import side_three
        return sum(g.columns*g.rows for g in side_three(W,H,a,b))
    n = long_maximum(W,H,a,b)
    if n is not None:
        return n
    if not exhaustive:
        raise SearchLimit("the remaining cases use the grid cap theorem")
    credit = 0
    if W//b>2*(a+(H+b-1)//b+8)**18:
        u = core_width(W,H,a,b)
        W,credit = u.width,u.tile_credit
    q = 1+W//b+H//b
    k = 200*q**3*(q+1)**2*(6+2*q*q)
    return credit+sum(g.columns*g.rows for g in best_k(W,H,a,b,k))
