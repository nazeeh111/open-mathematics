"""Polynomial arithmetic tests for binary pallet loading.

Print YES, NO, or UNKNOWN with the applicable proof. An UNKNOWN is never
used as a rejection. Core dimensions use normalized units. Read each witness in its reader's units.
The general NP question is unresolved.
"""
from argparse import ArgumentParser
from dataclasses import asdict, dataclass
import json
import sys

from additional_bounds import LARGE_WALL, additional, central_case, large_pallet
from bands import one_dimension, verify_bands
from capacity_lift import bounds as equivalent_bounds, verify as verify_equivalent
from crossing import interlace, verify_crossing
from coordinated import paired_strip
from three_cells import sharp_grids, sharp_maximum
from cyclic import (Grid, bar_bound, decide, footprint, normalized,
                    representations, verify_array, verify_grids)
from defect_family import Packing, Part, verify as check_parts
from exchanges import exchanges, verify_exchanges
from four import packing_bounds, verify_plan
from gap_ladder import ladder, verify_ladder
from gap_return import gap_plan, gap_upper, verify_gap
from groups import drift_exclusion, grouped_threshold
from large import BUDGET, large_decide, separated_obstruction
from layers import layers, verify_layers
from reverse_steps import find as backward_steps, verify as verify_backward
from inverse_stacks import bounds as inverse_bounds, verify as verify_inverse
from multiples import bounds as multiple_bounds, verify as verify_multiple
from one_change import bounds as change_bounds, verify as verify_change
from one_tile import last_tile, phase_exclusion, paired_threshold
from one_vacancy import find_hole, one_vacancy_grids
from period import fitting_height
from phase_bounds import (eight_grids, optimum_plan as phase_plan,
                          upper as phase_upper, verify_plan as verify_phase)
from packet_bounds import (bounds as packet_bounds, edge_grids, four_grids, level_grids,
                           verify as verify_packet)
from pass_bounds import (optimum_plan as pass_plan, upper as pass_upper,
                         verify_plan as verify_pass)
from sample_peaks import projection
from two_band import two_band, two_band_upper, verify_two_band
from samples import excluded as sample_exclusion
from signed_bands import long_decision, signs, verify_rule
from equality import reduced_decision
from distant import long_maximum
from side_three import side_three
from slots import near_grid, verify_patches
from staircase import product_threshold, staircase, verify_stair
from reservoir import stock_bounds
from stagger import stagger, verify_stagger
from strip import strip_grids
from three import many_domain, optimal_strip, optimum, verify_strip
from triangle import column_grids
from turns import arc_grids, circle, circle_upper, verify_circle
from two import two_grids
from unequal import unequal, verify_unequal
from weights import weight_exclusion


@dataclass(frozen=True)
class Answer:
    result: str
    proof: str
    board: tuple[int, int]
    witness: object = None


def verify_recursive(A, B, a, b, n, packing):
    """Bind an earlier recursive certificate to the requested board and count."""
    W, H, a, b, _ = normalized(A, B, a, b, n)
    if (type(packing) is not Packing or type(packing.parts) is not tuple
            or type(packing.a) is not int or type(packing.b) is not int
            or sorted((a,b)) != sorted((packing.a, packing.b)) or not packing.parts):
        return False
    def fields(t, size):
        return type(t) is tuple and len(t)==size and all(type(x) is int for x in t)

    for part in packing.parts:
        if (type(part) is not Part or type(part.width) is not int
                or type(part.height) is not int or type(part.children) is not tuple
                or (part.tile is not None and not fields(part.tile,2))
                or not all(fields(edge,3) for edge in part.children)):
            return False
    root = packing.parts[-1]
    if root.width > W or root.height > H:
        return False
    try:
        count, _ = check_parts(packing)
    except (ValueError, TypeError, IndexError):
        return False
    return count >= n


def classify(A, B, a, b, n):
    original = (A, B, a, b, n)
    W, H, a, b, _ = normalized(*original)
    a, b = sorted((a, b))
    # Longest paths in the two separation orders compact both dimensions.
    W, H = fitting_height(W, a, b), fitting_height(H, a, b)
    board = W, H
    p = a*b
    k = W*H - n*p
    if k < 0:
        return Answer("NO", "compacted area", board)

    def layout(gs, proof):
        if sum(g.columns*g.rows for g in gs) < n:
            return Answer("NO", proof, board)
        if not verify_grids(*original, gs):
            raise ArithmeticError("grid certificate failed")
        return Answer("YES", proof, board, gs)

    if min(W,H) < b or a == b:
        return layout(strip_grids(W,H,a,b), "single orientation")
    if a == 2:
        return layout(two_grids(W,H,a,b), "short side two")
    if a == 3:
        return layout(side_three(W,H,a,b), "short side three")
    if min(W,H) < 2*b:
        return layout(strip_grids(W,H,a,b), "two end stacks")
    if a == 1:
        return Answer("YES" if large_bar(W,H,b,n) else "NO", "unit bars", board)
    if min(W,H) >= BUDGET*p and W*H >= 5*a*(BUDGET*p)**2:
        ok = large_decide(W,H,a,b,n)
        return Answer("YES" if ok else "NO", "uniform Barnes range", board)
    if k < footprint(W,H,a,b):
        return Answer("NO", "bar lower bound on waste", board)
    if last_tile(W,H,a,b,n):
        return Answer("YES", "one-tile theorem", board)
    if k == 1:
        hole = find_hole(W,H,a,b)
        if hole is None:
            return Answer("NO", "one vacancy", board)
        boxes = one_vacancy_grids(W,H,a,b,*hole)
        return layout([Grid(x,y,u,v,w//u,h//v) for x,y,w,h,u,v in boxes],
                      "one vacancy")
    special = central_case(*original)
    if special is not None:
        ok, proof, evidence = special
        return Answer("YES" if ok else "NO", proof, board, evidence)
    if min(W,H) >= LARGE_WALL*p:
        decision = large_pallet(*original)
        if decision is not None:
            ok, proof, evidence = decision
            return Answer("YES" if ok else "NO", proof, board, evidence)
    if ((0 < k < a or 0 < k == bar_bound(W,H,a) == bar_bound(W,H,b))
            and max(representations(W,a,b), representations(H,a,b)) <= 1):
        witness = decide(W,H,a,b,n)
        if witness is None:
            return Answer("NO", "cyclic array criterion", board)
        if not verify_array(*original, witness):
            raise ArithmeticError("array certificate failed")
        return Answer("YES", "cyclic array criterion", board, witness)
    if ((0 < k < a or 0 < k == bar_bound(W,H,a) == bar_bound(W,H,b))
            and min(representations(W,a,b), representations(H,a,b)) <= 1):
        witness = one_dimension(W,H,a,b,n)
        if witness is False:
            return Answer("NO", "full-row bound", board)
        if witness is not None:
            if not verify_bands(*original,witness,board):
                # A certificate describes an exact construction on the core.
                # Damaged or incompatible original dimensions must never pass.
                raise ArithmeticError("band certificate failed")
            long_axis = H if witness.transpose else W
            return Answer("YES", witness.method(long_axis)+" bands",board,witness)
        witness = interlace(W,H,a,b,n)
        if witness is False:
            return Answer("NO", "two layers of diagonals", board)
        if witness is not None:
            if not verify_crossing(*original,witness,board):
                raise ArithmeticError("crossing certificate failed")
            return Answer("YES", "interlaced bands", board, witness)
        witness=layers(W,H,a,b,n)
        if witness is False:
            return Answer("NO", "column mass paths", board)
        if witness is not None:
            if not verify_layers(*original,witness,board):
                raise ArithmeticError("split-band certificate failed")
            return Answer("YES", "split bands", board, witness)
    if 0 < k == bar_bound(W,H,a) == bar_bound(W,H,b):
        step = staircase(W,H,a,b,n)
        if step is not None:
            if not verify_stair(*original,step,board):
                raise ArithmeticError("staircase certificate failed")
            return Answer("YES", "two-dimensional staircase", board, step)
        if product_threshold(W,H,a,b):
            return Answer("YES", "Euclidean product dissection", board)
        if grouped_threshold(W,H,a,b):
            return Answer("YES", "grouped Euclidean dissection", board)
        if paired_threshold(W,H,a,b,n):
            return Answer("YES", "paired product dissection", board)
    bounds = stock_bounds(W,H,a,b,n)
    if bounds is not None and n<=bounds[0]:
        return Answer("YES", "logarithmic-area bound", board, bounds[2])
    wide = unequal(W,H,a,b,n)
    if wide is not None:
        if not verify_unequal(*original,wide,board):
            raise ArithmeticError("unequal band certificate failed")
        return Answer("YES", "unequal bands", board, wide)
    patches = near_grid(W,H,a,b,n)
    if patches is False:
        return Answer("NO", "short-side grid bound", board)
    if patches is not None:
        if not verify_patches(*original,patches):
            raise ArithmeticError("balanced patch certificate failed")
        return Answer("YES", "balanced patches", board, patches)
    plan=stagger(W,H,a,b,n)
    if plan is False:
        return Answer("NO", "two residue samples", board)
    if plan is not None:
        if not verify_stagger(*original,plan,board):
            raise ArithmeticError("staggered region certificate failed")
        return Answer("YES", "staggered regions", board, plan)
    upper, plan = change_bounds(*original[:4])
    if plan is not None:
        if n > upper:
            return Answer("NO", "one change in each line capacity", board)
        if n <= plan.count:
            if not verify_change(*original, plan):
                raise ArithmeticError("one-change certificate failed")
            return Answer("YES", "one change in each line capacity", board, plan)
    upper, plan = multiple_bounds(*original[:4])
    if plan is not None:
        if n > upper:
            return Answer("NO", "multiples of the long side", board)
        if n <= plan.count:
            if not verify_multiple(*original, plan):
                raise ArithmeticError("multiple-period certificate failed")
            return Answer("YES", "multiples of the long side", board, plan)
    upper, plan = inverse_bounds(*original[:4])
    if upper is not None and n > upper:
        return Answer("NO", "modular inverse bound", board)
    if plan is not None and n <= plan.count:
        if not verify_inverse(*original, plan):
            raise ArithmeticError("modular inverse certificate failed")
        return Answer("YES", "modular inverse stacks", board, plan)
    plan = backward_steps(*original[:4])
    if plan is not None and n <= plan.count:
        if not verify_backward(*original, plan):
            raise ArithmeticError("backward step certificate failed")
        return Answer("YES", "backward steps", board, plan)
    upper, plan = equivalent_bounds(*original[:4])
    if plan is not None:
        if n > upper:
            return Answer("NO", "equal line capacities", board)
        if n <= plan.count:
            if not verify_equivalent(*original, plan):
                raise ArithmeticError("line capacity certificate failed")
            return Answer("YES", "equal line capacities", board, plan)
    band_plan=exchanges(W,H,a,b,n)
    if band_plan is False:
        return Answer("NO", "two column slopes", board)
    if band_plan is not None:
        if not verify_exchanges(*original,band_plan):
            raise ArithmeticError("group exchange certificate failed")
        return Answer("YES", "group exchanges", board, band_plan)
    if min(W,H)<3*b or (min(W,H)-b)%a==0 or many_domain(min(W,H),a,b):
        plan = optimal_strip(W,H,a,b)
        if plan is not None:
            if optimum(plan)<n:
                return Answer("NO", "strip optimum", board)
            if not verify_strip(*original,plan):
                raise ArithmeticError("strip certificate failed")
            return Answer("YES", "strip optimum", board, plan)
    if (separated_obstruction(W,H,a,b,n) or
            separated_obstruction(H,W,a,b,n)):
        return Answer("NO", "separated phases", board)
    if phase_exclusion(W,H,a,b,n):
        return Answer("NO", "separated column classes", board)
    if weight_exclusion(W,H,a,b,n):
        return Answer("NO", "orientation weights", board)
    if drift_exclusion(W,H,a,b,n):
        return Answer("NO", "signed prefix differences", board)
    try:
        gs = strip_grids(W,H,a,b)
    except ValueError:
        pass
    else:
        return layout(gs, "affine columns")
    gs = four_grids(*original[:4]) or level_grids(*original[:4])
    if gs is not None:
        return layout(gs, "separated groups of intervals")
    gs = edge_grids(*original[:4])
    if gs is not None:
        return layout(gs, "one sample")
    upper, step = packet_bounds(*original[:4])
    if upper is not None and n > upper:
        return Answer("NO", "matched intervals", board)
    if step is not None and n <= step.count:
        if not verify_packet(*original, step):
            raise ArithmeticError("packet certificate failed")
        return Answer("YES", "matched intervals", board, step)
    try:
        gs = column_grids(W,H,a,b,transpose=W<H,require_triangle=True)
    except ValueError:
        pass
    else:
        return layout(gs, "triangle of column profiles")
    for axis in (False, True):
        gs = column_grids(W,H,a,b,transpose=axis)
        if verify_grids(*original, gs):
            return Answer("YES", "two grids", board, gs)
    # Read the signed formulas on the original normalized board. Previous
    # decisions may use the compacted board, which has the same capacity.
    if a>=4:
        raw_w,raw_h,_,_,_ = normalized(*original)
        long_count = long_maximum(*original[:4])
        if long_count is not None:
            return Answer("YES" if n<=long_count else "NO", "long strip optimum", board)
        long_result = long_decision(*original)
        if long_result is True:
            for t in (*signs(raw_w,raw_h,a,b),*signs(raw_h,raw_w,a,b)):
                if verify_rule(*original,t):
                    return Answer("YES", "signed band exchanges", board, t)
            raise ArithmeticError("missing signed construction")
        if long_result is False:
            return Answer("NO", "signed residue obstruction", board)
        if raw_w*raw_h-n*p == bar_bound(raw_w,raw_h,b):
            reduced = reduced_decision(*original)
            if reduced is not None:
                return Answer("YES" if reduced else "NO", "bar equality reduction", board)
    # The two projections use the same areas but can favor a different
    # choice of strip axis. The helper checks both against the raw inputs.
    special = sharp_maximum(*original[:4])
    if special is not None:
        if n>special:
            return Answer("NO", "middle vacancy", board)
        return layout(sharp_grids(*original[:4]), "three vacant cells excluded")
    t = paired_strip(*original[:4])
    if t is not None:
        return Answer("YES" if t.count>=n else "NO", "paired column lists", board, t)
    t = two_band(*original[:4])
    if t is not None:
        if n>t.count:
            return Answer("NO", "two-band optimum", board)
        if not verify_two_band(*original,t):
            raise ArithmeticError("invalid two-band certificate")
        return Answer("YES", "two-band optimum", board, t)
    upper,plan=packing_bounds(*original[:4])
    if optimum(plan)>=n:
        if not verify_plan(*original,plan):
            raise ArithmeticError("row and column certificate failed")
        return Answer("YES", "row and column bounds", board, plan)
    if n>upper:
        return Answer("NO", "row and column bounds", board)
    ub = two_band_upper(*original[:4])
    if ub is not None and n>ub:
        return Answer("NO", "two-band count obstruction", board)
    if sample_exclusion(*original):
        return Answer("NO", "sample intersections", board)
    if projection(*original).excluded():
        return Answer("NO", "coupled sample maxima", board)
    upper = circle_upper(*original[:4])
    if upper is not None and n>upper:
        return Answer("NO", "intervals on a circle", board)
    gs = arc_grids(*original[:4])
    if gs is not None:
        return layout(gs, "four grids between probe columns")
    c = circle(*original[:4])
    if c is not None:
        if n>c.upper:
            return Answer("NO", "circle arithmetic", board)
        if n<=c.lower:
            if not verify_circle(*original,c):
                raise ArithmeticError("circle certificate failed")
            return Answer("YES", "circle arithmetic", board, c)
    upper = gap_upper(*original[:4])
    if upper is not None and n > upper:
        return Answer("NO", "interval selection", board)
    step = ladder(*original[:4])
    if step is not None and n <= step.lower:
        if not verify_ladder(*original, step):
            raise ArithmeticError("repeated exchanges", original)
        return Answer("YES", "repeated exchanges", board, step)
    step = gap_plan(*original[:4])
    if step is not None and n <= step.lower:
        if not verify_gap(*original, step):
            raise ArithmeticError("filled gap schedule", original)
        return Answer("YES", "filled gap schedule", board, step)
    upper = phase_upper(*original[:4])
    if upper is not None and n > upper:
        return Answer("NO", "band phases", board)
    gs = eight_grids(*original[:4])
    if gs is not None:
        return layout(gs, "eight grids and full periods")
    step = phase_plan(*original[:4])
    if step is not None:
        if n > step.count:
            return Answer("NO", "band phases", board)
        if not verify_phase(*original, step):
            raise ArithmeticError("phase certificate failed")
        return Answer("YES", "band phases", board, step)
    upper = pass_upper(*original[:4])
    if upper is not None and n > upper:
        return Answer("NO", "sample order", board)
    step = pass_plan(*original[:4])
    if step is not None:
        if n > step.count:
            return Answer("NO", "sample order", board)
        if not verify_pass(*original, step):
            raise ArithmeticError("sample order certificate failed")
        return Answer("YES", "sample order", board, step)
    result = additional(*original)
    if result is not None:
        ok, proof, evidence = result
        return Answer("YES" if ok else "NO", proof, board, evidence)
    return Answer("UNKNOWN", "no applicable decision or witness", board)


def large_bar(W, H, b, n):
    return W*H >= b*n + bar_bound(W,H,b)


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("A", "B", "a", "b", "n"):
        parser.add_argument(name, type=lambda s: int(s, 0),
                            help="positive decimal, 0b binary or 0x hexadecimal")
    if hasattr(sys, "set_int_max_str_digits"):
        # JSON includes the decimal form of potentially very large tile counts.
        sys.set_int_max_str_digits(0)
    args = parser.parse_args()
    try:
        result = classify(args.A, args.B, args.a, args.b, args.n)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result), separators=(",", ":")))


if __name__ == "__main__":
    main()
