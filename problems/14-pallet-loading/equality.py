"""Exact arithmetic reduction and a parameterized algorithm at the bar bound.

Inputs are the original five positive integers. The optional large searches
are demonstration-limited unless explicitly given an unlimited budget.
SearchLimit is never interpreted as a NO answer.
"""
from cyclic import Grid, bar_bound, normalized, verify_grids
from grid_kernel import best_k
from large import BUDGET, large_decide
from mixed_strip import Budget, SearchLimit, find, hits, restore
from signed_bands import long_decision, signs
from two import two_maximum
from side_three import side_three


def _raw(A,B,u,v,n):
    W,H,u,v,_ = normalized(A,B,u,v,n)
    a,b = sorted((u,v))
    if W*H-n*a*b!=bar_bound(W,H,b):
        raise ValueError("requires equality with the longer side's bar bound")
    return W,H,a,b,n


def _smaller(W,H,a,b,n):
    good = tuple(signs(W,H,a,b))
    if len(good)!=1 or a==1:
        return None
    t = good[0]
    steps = (b-1-t.D-t.F)//a
    if steps<=0:
        return None
    c = b-steps*a
    w,h = W-steps*a*t.Q,H-steps*a*t.S
    m = n-steps*t.Q*t.S
    if min(w,h,c,m)<=0 or w*h-m*a*c!=t.product or bar_bound(w,h,c)!=t.product:
        raise ArithmeticError("inconsistent smaller board")
    return w,h,a,c,m


def shorten(A,B,u,v,n):
    """Return an equivalent normalized five-tuple, or unchanged if inapplicable.

    The resulting period c may be below a. Keep a,c in this order.
    The original target waste is now tight for c, which need not be longer.
    """
    p = _raw(A,B,u,v,n)
    return _smaller(*p) or p


def lift(A,B,u,v,n,grids):
    """Lift grid coordinates on shorten(...) directly, checking both boards."""
    W,H,a,b,n = _raw(A,B,u,v,n)
    w,h,_,c,m = shorten(A,B,u,v,n)
    if type(grids) is not tuple or not verify_grids(w,h,a,c,m,grids):
        raise ValueError("invalid smaller packing")
    if b==c:
        return grids
    t, = signs(W,H,a,b)
    i,j = (t.D,t.F) if t.sign==1 else (0,0)

    def pos(x,residue):
        return x + (b-c)*hits(x,c,residue)

    out = []
    for g in grids:
        left,bottom = pos(g.x,i),pos(g.y,j)
        right,top = pos(g.x+g.w*g.columns,i),pos(g.y+g.h*g.rows,j)
        x,y = (b,a) if g.w==c else (a,b)
        cols,r1 = divmod(right-left,x)
        rows,r2 = divmod(top-bottom,y)
        if r1 or r2:
            raise ArithmeticError("incorrect subdivision")
        out.append(Grid(left,bottom,x,y,cols,rows))
    if not verify_grids(A,B,u,v,n,out):
        raise ArithmeticError("incorrect lifted packing")
    return tuple(out)


def elementary(W,H,a,b,n):
    """Small sides, one orientation, perfect tilings and large-board tests."""
    if min(W,H)<b:
        return max((W//a)*(H//b),(W//b)*(H//a))>=n
    if max(bar_bound(W,H,a),bar_bound(W,H,b))>W*H-n*a*b:
        return False
    if a==1:
        return True
    if W*H==n*a*b:
        def fill(z):
            return z >= (z*pow(b,-1,a)%a)*b
        return fill(W) and fill(H) and bar_bound(W,H,a)==bar_bound(W,H,b)==0
    if a==2:
        return n<=two_maximum(W,H,a,b)
    if a==3:
        return n<=sum(z.rows*z.columns for z in side_three(W,H,a,b))
    if min(W,H)>=BUDGET*a*b and W*H>=5*a*(BUDGET*a*b)**2:
        return large_decide(W,H,a,b,n)
    return long_decision(W,H,a,b,n)


def reduced_decision(A,B,u,v,n):
    """Polynomial bit-time test after taking every available strict step."""
    W,H,a,b,n = _raw(A,B,u,v,n)
    while True:
        ans = elementary(W,H,a,b,n)
        if ans is not None:
            return ans
        small = _smaller(W,H,a,b,n)
        if small is None:
            return None
        W,H,a,b,n = small
        if b<a:
            a,b = b,a
        if W*H-n*a*b!=bar_bound(W,H,b):
            return elementary(W,H,a,b,n)


def decide(A,B,u,v,n,budget=None):
    """On the promised inputs, exact with Budget(None,None).

    The cap on the size of an exhaustive grid search is deliberately large
    in the proof. With finite resources a search can stop with SearchLimit.
    """
    W,H,a,b,n = _raw(A,B,u,v,n)
    if budget is None:
        budget = Budget()
    ans = reduced_decision(A,B,u,v,n)
    if ans is not None:
        return ans
    W,H = max(W,H),min(W,H)
    # The large-board case has already been handled. S is polynomial in a.
    parts = tuple(signs(W,H,a,b))
    if not parts:
        raise ArithmeticError("missing a sign after the elementary cases")
    if any(t.Q<=2*(a+t.S+4)**18 for t in parts):
        q = 1+W//b+H//b
        k = 200*q**3*(q+1)**2*(6+2*q*q)
        if budget.nodes is not None or budget.extent is not None:
            raise SearchLimit("exhaustive grid search requires an unlimited budget")
        best = best_k(W,H,a,b,k)
        return sum(g.columns*g.rows for g in best)>=n
    from signed_bands import rule
    for t in parts:
        if rule(t)=="excluded":
            continue
        if t.F>=(a+t.S+4)**3:
            raise ArithmeticError("unhandled large remainder")
        z = find(t,0,budget)
        if z is not None:
            if not verify_grids(W,H,a,b,n,restore(t,0,z)):
                raise ArithmeticError("bad lifted mixed seed")
            return True
    return False
