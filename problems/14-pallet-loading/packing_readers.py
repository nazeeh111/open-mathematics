"""Additional exact decisions and one-sided bounds for the five inputs.

The optional reader returns (answer, proof, evidence) or None. A failed
restricted layout search never rejects a request. Binary words are for
the reader named in the proof. Certificates in physical coordinates are
checked before any conversion to the shared normalized Grid format.
"""

from math import gcd

import below_area
from extended_tests import extended
import half_reader
import other_side
import prefix_sweeps
import consecutive_width
import corner_grids
import corner_pairs
import corner_pass
from diagonal_reader import limit
import farey_price
import flexible_layers
import grid_growth
import lifted_schedule
import offset_windows
import price_grids
import price_ranks
import rank_grids
import residue_windows
import signed_blocks
import zero_width
from chain_cuts import verify as verify_chain
from cyclic import Grid, normalized, verify_grids


def _as_grids(args, records):
    unit = gcd(args[2], args[3])
    if any(x % unit or y % unit for x,y,_,_,_,_ in records):
        raise ArithmeticError("unaligned physical grid")
    boxes = tuple(Grid(x//unit, y//unit, w//unit, h//unit, c, r)
                  for x,y,w,h,c,r in records)
    if not verify_grids(*args, boxes):
        raise ArithmeticError("grid verification failed")
    return boxes


def windows(A, B, a, b, n):
    args = A, B, a, b, n
    for reader, name in ((residue_windows, "residue windows"),
                         (offset_windows, "offset windows")):
        plan = reader.bounds(A,B,a,b)
        if plan is None:
            continue
        if n > plan.upper:
            return False, name, plan
        if plan.exact:
            if not reader.verify(*args, plan):
                raise ArithmeticError("unverified interval bound")
            boxes = reader.grids(A,B,a,b)
            if boxes:
                return True, name + " with four grids", _as_grids(args, boxes)
            return True, name + " on a long strip", plan

    plan = signed_blocks.bounds(A,B,a,b)
    if plan is None:
        return None
    if n > plan.upper:
        return False, "alternating signs", plan
    if n <= plan.lower:
        bits = signed_blocks.encode(A,B,a,b)
        if not signed_blocks.verify_bits(*args, bits):
            raise ArithmeticError("signed block word failed")
        return True, "alternating signs", bits
    return None


def width_tests(A, B, a, b, n):
    args = A, B, a, b, n
    for reader, name in ((consecutive_width, "consecutive counts"),
                         (zero_width, "width near a multiple")):
        decision = reader.decide(*args)
        if decision is None:
            continue
        flag, word = decision
        if flag and not reader.verify(*args, word):
            raise ArithmeticError("width certificate failed")
        return flag, name, word
    return None


def complementary(A, B, a, b, n):
    """Use the class lower bound and only unrestricted exclusions."""
    args = A, B, a, b, n
    family = corner_pairs.bounds(A,B,a,b)
    if family is None:
        return None
    ok = corner_pass.decide(*args)
    if ok is None:
        # The signed-array theorem also covers both zero period counts.
        # Membership in the family was checked above. The arithmetic
        # threshold is sufficient to decide, even for a huge core.
        t,p,q = family.t,family.p,family.q
        r,e = divmod(t,2)
        full = t == 1 or (min(p,q) >= 1 and r <= limit(p,q,e))
        W,H,u,v,_ = normalized(*args)
        capacity = W*H//(u*v) - int(not full)
        return n <= capacity, "diagonal array", (t,p,q,family.transpose,capacity)
    if not ok:
        return False, "two ranks or area", None
    if n <= family.lower:
        if not verify_chain(*args, family.bits):
            raise ArithmeticError("corner chain failed")
        return True, "complementary chain", family.bits
    plan = corner_pass.sweep(A,B,a,b)
    if not corner_pass.check(*args, plan):
        raise ArithmeticError("band sweep failed")
    return True, "complementary sweep", plan


def layers(A, B, a, b, n):
    args = A, B, a, b, n
    for reader, name in ((rank_grids, "grid panels"),
                         (lifted_schedule, "lifted schedule"),
                         (flexible_layers, "shifting staircase")):
        plan = reader.decide(*args)
        if plan is False:
            return False, name, None
        if plan is None:
            continue
        if not reader.verify(*args, plan):
            raise ArithmeticError("layer certificate failed")
        if reader is lifted_schedule:
            bits = reader.encode(*args, plan)
            if reader.read(*args, bits) != plan:
                raise ArithmeticError("lifted schedule code failed")
            return True, name, bits
        return True, name, plan
    return None


def prices(A, B, a, b, n):
    args = A, B, a, b, n
    plan = price_ranks.recognize(*args)
    if plan is not None:
        bits = price_ranks.encode(*args, plan)
        if price_ranks.read(*args, bits) != plan:
            raise ArithmeticError("rank-three certificate failed")
        return n <= plan.target, "rank-three price and layout", bits
    p = price_grids.bounds(*args)
    if p is not None:
        if n <= p.count:
            return True, "two products with grids", _as_grids(args, p.grids)
        if n > p.upper:
            return False, "two-product bound", (p.upper.numerator, p.upper.denominator)
    answer = farey_price.decide(*args)
    if answer is not None:
        return answer, "two products after a change of lengths", farey_price.bound(*args)
    return None


def inverse_tests(A, B, a, b, n):
    """Complementary residues near the inverse midpoint, in both orders."""
    try:
        exact = half_reader.Pallet(A,B,a,b)
    except ValueError:
        pass
    else:
        return (exact.fits(n), "positive inverse displacements",
                (*exact.normalized,exact.swapped,exact.capacity))

    W,H,u,v,_ = normalized(A,B,a,b,n)
    top,t = divmod(W*H,u*v)
    if not 1 <= t < min(u,v)-1:
        return None
    for x,y in ((u,v),(v,u)):
        try:
            _,_,w0,h0 = other_side.negative(x,y,t,0,0)
        except ValueError:
            continue
        for transposed,w,h in ((False,W,H),(True,H,W)):
            p,r = divmod(w-w0,x*y)
            q,s = divmod(h-h0,x*y)
            if r or s or min(p,q)<0:
                continue
            layout = other_side.PartialPacking(x,y,t,p,q)
            if (layout.W,layout.H,layout.floor) != (w,h,top):
                raise ArithmeticError("wrong inverse-displacement board")
            lower = layout.n or 0
            upper = top-int(layout.decision is False)
            if n<=lower or n>upper:
                return (n<=lower, "negative inverse displacements",
                        (x,y,t,p,q,transposed,lower,upper))
    return None


def sweeps(A, B, a, b, n):
    """Decide only from a successful construction or a proved upper bound."""
    args = A,B,a,b,n
    try:
        result = prefix_sweeps.assess(*args)
    except ValueError:
        pass
    else:
        if result.answer is not None:
            c = result.parameters
            return (result.answer, result.proof,
                    (c.a,c.b,c.t,c.eta,c.theta,c.p,c.q,result.lower,result.upper))
    # The physical reader includes sides of length two and more sign orders.
    records = below_area.certificate(A,B,a,b)
    if records and below_area.verify(*args,records):
        return True, "one below area in at most nine grids", _as_grids(args,records)
    return None


def read_cases(A, B, a, b, n):
    args = A, B, a, b, n
    W, H, u, v, _ = normalized(*args)
    if min(W,H) < max(u,v) or min(u,v) == 1:
        return None  # elementary cases handled in both callers
    for test in (windows, width_tests, complementary, layers, prices):
        decision = test(*args)
        if decision is not None:
            return decision
    x, y = sorted((u,v))
    if y == 3*x*x+1:
        P, i = divmod(W+x+y, x*y)
        Q, j = divmod(H+x+y, x*y)
        if not (i or j) and min(P,Q) >= 4:
            plan = grid_growth.eleven(x,P,Q)
            if n > plan.count:
                return False, "area above eleven grids", None
            boxes = tuple(Grid(*item) for item in plan.grids)
            if not verify_grids(*args, boxes):
                raise ArithmeticError("eleven-grid layout failed")
            return True, "eleven grids at the area bound", boxes
    for test in (inverse_tests, sweeps, extended):
        decision = test(*args)
        if decision is not None:
            return decision
    boxes = corner_grids.certificate(*args)
    if boxes is not None:
        if not corner_grids.verify(*args, boxes):
            raise ArithmeticError("four-grid certificate failed")
        return True, "four corner grids", _as_grids(args, boxes)
    return None
