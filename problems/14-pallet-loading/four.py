"""Constructive upper and lower bounds for all positive binary pallets.

On strips below four long sides the lower endpoint is at most one short.
The returned witness is a tuple of grids or a run-encoded BandPlan.
No routine expands an unbounded number of layers or tiles.
"""
from cyclic import footprint, normalized, verify_grids
from farey import BandPlan, band_bounds, verify_bands
from integer_height import integer_height
from one_three import one_three
from period import fitting_height
from side_three import side_three
from three import _flip, optimal_strip, optimum
from two import two_grids
from two_three import _directed as two_layers


def verify_plan(A,B,a,b,n,plan):
    """Test a positive requested count on the original, unscaled input.

    For an empty packing every positive request fails. A count of zero
    is outside the five-input decision problem.
    """
    if type(plan) is BandPlan:
        return verify_bands(A,B,a,b,n,plan)
    return type(plan) is tuple and verify_grids(A,B,a,b,n,plan)


def _small(plan):
    if type(plan) is tuple:
        return plan
    if plan.slots>17:
        raise ArithmeticError("only for at most three full bands")
    return tuple(g for i in range(plan.slots) if (g:=plan.grid_at(i)))


def packing_bounds(A,B,a,b):
    """Return (upper, plan). The count of plan is the attained lower bound.

    If n is above the upper bound, the answer is no. If n is at or
    below the count, the answer is yes. Otherwise no decision is made.
    """
    raw = A,B,a,b
    W,H,a,b,_ = normalized(*raw,1)
    a,b = sorted((a,b))
    W,H = fitting_height(W,a,b),fitting_height(H,a,b)
    short = min(W,H)
    if not short:
        return 0,()
    if a==2:
        boxes = tuple(two_grids(*raw))
        return optimum(boxes),boxes
    if a==3:
        boxes = side_three(*raw)
        return optimum(boxes),boxes
    if short<4*b or a==1:
        plan = optimal_strip(*raw)
        if plan is not None:
            if a>1:
                plan = _small(plan)
            return optimum(plan),plan
        boxes = integer_height(*raw)
        if boxes is not None:
            return optimum(boxes),boxes
        entry = one_three(*raw)
        if entry is not None:
            return entry

    upper = (W*H-footprint(W,H,a,b))//(a*b)
    plans = []
    if short<4*b:
        # The height with coefficient 2 may occur on either or both walls.
        for flip,w,h in ((False,W,H),(True,H,W)):
            if h<4*b and (h-2*b)%a==0:
                top,boxes = two_layers(w,h,a,b)
                upper = min(upper,top)
                if flip:
                    boxes = tuple(map(_flip,boxes))
                if optimum(boxes)==upper:
                    return upper,boxes
                plans.append(boxes)

    # The second orientation on a short strip might have exponentially
    # many layers. In that case keep the directly indexed certificate.
    top,plan = band_bounds(*raw)
    upper = min(upper,top)
    plans.append(_small(plan) if short<4*b and plan.H<4*b else plan)
    plan = max(plans,key=optimum)
    if optimum(plan)>upper or (short<4*b and upper-optimum(plan)>1):
        raise ArithmeticError("inconsistent packing interval")
    return upper,plan
