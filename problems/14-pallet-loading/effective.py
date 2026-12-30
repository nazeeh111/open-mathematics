"""Combine the effective algorithms for binary pallet loading.

decide is complete on the first-excess promise and for a <= 6 when
exhaustive=True. On other inputs it can still return a proved answer.
SearchLimit means that a search was not exhausted. ValueError means
the inputs are invalid or the requested guarantee does not apply.
"""
from additional_bounds import LARGE_WALL, additional, central_case, large_pallet
from capacity_lift import bounds as equivalent_bounds
from cyclic import bar_bound, footprint, normalized
from distant import _compact
from equality import decide as at_equality
from grid_kernel import best_k
from mixed_strip import Budget, SearchLimit
from reverse_steps import find as backward_steps
from inverse_stacks import bounds as inverse_bounds
from multiples import bounds as multiple_bounds
from one_change import bounds as change_bounds
from packet_bounds import bounds as packet_bounds, edge_grids, four_grids, level_grids
from pass_bounds import optimum_plan as pass_plan, upper as pass_upper
from period import reduce_width
from phase_bounds import eight_grids, optimum_plan, upper as phase_upper
from seams import core_width
from side_three import side_three
from signed_bands import Strip
from turns import circle, exact_circle, one_slot_core
from two import two_maximum
from wall_words import two_turns, word_core, word_grids


def _grids(w, h, a, b, n, exhaustive):
    if n <= 0:
        return True
    q = 1+w//b+h//b
    cap = min(n, 200*q**3*(q+1)**2*(6+2*q*q))
    for k in (min(2, cap), cap):
        if k > 2 and not exhaustive:
            raise SearchLimit("the remaining case uses the ratio grid theorem")
        if sum(g.rows*g.columns for g in best_k(w, h, a, b, k)) >= n:
            return True
        if k == cap:
            return False
    raise ArithmeticError("unreachable grid cap")


def _direct(t, alpha, beta, e):
    """Sufficient constructions in Sections 4 and 5, after the early cases."""
    a, b, D, F = t.a, t.b, t.D, t.F
    m = t.S-beta
    if not (1 <= beta < a and 2 <= m <= a and F < a*a and
            alpha >= 2*(b//a) and D and F):
        return False
    if e >= b-D-F:
        return True
    if t.sign == 1:
        return e > 0 and e >= min(D % a, (-D) % a)
    if e >= D:
        return True
    if a == 5 and beta == 1 and m in (4, 5) and e >= 3:
        ell = b % a
        if (ell == 2 and F == 2*m-5) or (ell == 3 and F == 3*m-10):
            return True
        if ell == 3 and F == 3*m-5:
            return True
    return False


def decide(A, B, u, v, n, *, exhaustive=False):
    """True and False refer to the original five integers.

    The unbounded mode can require the full doubly exponential search.
    Shortcuts here do not replace the separate classify.py dispatcher.
    """
    normalized(A, B, u, v, n)
    if type(exhaustive) is not bool:
        raise ValueError("exhaustive must be boolean")
    W, H, a, b, _ = _compact(A, B, u, v)
    if H < b:
        return n <= (W//b)*(H//a)
    loss = W*H-n*a*b
    if loss < footprint(W, H, a, b):
        return False
    if a == 1:
        return True
    if n <= max((W//a)*(H//b), (W//b)*(H//a)):
        return True
    if a == 2:
        return n <= two_maximum(W, H, a, b)
    if a == 3:
        return n <= sum(g.columns*g.rows for g in side_three(W, H, a, b))
    if H >= 3*a*b and W >= 30*a*a*b:
        return True
    special = central_case(A,B,u,v,n)
    if special is not None:
        return special[0]
    if H >= LARGE_WALL*a*b:
        decision = large_pallet(A, B, u, v, n)
        if decision is not None:
            return decision[0]
    if two_turns(W, H, a, b) is not None:
        return True  # the footprint test already checked the area floor
    ub, plan = change_bounds(A, B, u, v)
    if plan is not None:
        if n > ub:
            return False
        if n <= plan.count:
            return True
    ub, plan = multiple_bounds(A, B, u, v)
    if plan is not None:
        if n > ub:
            return False
        if n <= plan.count:
            return True
    ub, plan = inverse_bounds(A, B, u, v)
    if ub is not None and n > ub:
        return False
    if plan is not None and n <= plan.count:
        return True
    plan = backward_steps(A, B, u, v)
    if plan is not None and n <= plan.count:
        return True
    ub, plan = equivalent_bounds(A, B, u, v)
    if plan is not None:
        if n > ub:
            return False
        if n <= plan.count:
            return True
    ub = phase_upper(A, B, u, v)
    if ub is not None and n > ub:
        return False
    if eight_grids(A, B, u, v) is not None:
        return True  # the bound just checked is attained on this family
    plan = optimum_plan(A, B, u, v)
    if plan is not None:
        return n <= plan.count
    ub = pass_upper(A, B, u, v)
    if ub is not None and n > ub:
        return False
    plan = pass_plan(A, B, u, v)
    if plan is not None:
        return n <= plan.count
    gs = four_grids(A, B, u, v) or level_grids(A, B, u, v) or edge_grids(A, B, u, v)
    if gs is not None:
        return n <= sum(g.rows*g.columns for g in gs)
    ub, plan = packet_bounds(A, B, u, v)
    if ub is not None and n > ub:
        return False
    if plan is not None and n <= plan.count:
        return True
    more = additional(A, B, u, v, n)
    if more is not None:
        return more[0]
    budget = Budget(None, None) if exhaustive else Budget()
    if loss == bar_bound(W, H, b):
        return at_equality(W, H, a, b, n, budget)
    if W < 800*a**4*b:
        return _grids(W, H, a, b, n, exhaustive)

    # The height here is less than 3ab. Keep whole ab-strips outside
    # the searched board whenever the numerical width period suffices.
    def on_core(core):
        return _grids(core.width, core.height, a, b, n-core.tile_credit, exhaustive)

    if b < 4*a**3:
        return on_core(reduce_width(W, H, a, b))
    alpha = H*pow(a, -1, b) % b
    U = alpha*a
    beta = (H-U)//b
    if beta < a and (beta == 0 or U < b):
        return on_core(core_width(W, H, a, b))
    if beta < a and b < U < b+a**3:
        return on_core(one_slot_core(W, H, a, b))
    plan = circle(W, H, a, b)
    if plan is not None:
        if n <= plan.lower:
            return True
        if n > plan.upper:
            return False
        return n <= exact_circle(W, H, a, b, budget)
    sign = 1 if W % b+H % b <= b else -1
    t = Strip(W, H, a, b, sign)
    e, rem = divmod(loss-t.product, b)
    if rem or e < 0:
        raise ArithmeticError("inconsistent residue product")
    if _direct(t, alpha, beta, e):
        return True
    if word_core(W, H, a, b, n) is not None:
        return word_grids(W, H, a, b, n, max_grids=None if exhaustive else 2) is not None
    if a <= 6 or e <= 1:
        raise ArithmeticError("uncovered case in the effective algorithm")
    raise ValueError("outside the first-excess and short-side guarantees")


def six_maximum(A, B, u, v, *, exhaustive=False):
    """Optimize on the short-side promise using the same search policy."""
    normalized(A, B, u, v, 1)
    W, H, a, b, _ = _compact(A, B, u, v)
    if a > 6:
        raise ValueError("requires normalized short side at most six")
    lo = max((W//a)*(H//b), (W//b)*(H//a))
    hi = (W*H-footprint(W, H, a, b))//(a*b)
    if hi > lo:
        if decide(A, B, u, v, hi, exhaustive=exhaustive):
            return hi
        hi -= 1
    while lo < hi:
        mid = (lo+hi+1)//2
        if decide(A, B, u, v, mid, exhaustive=exhaustive):
            lo = mid
        else:
            hi = mid-1
    return lo
