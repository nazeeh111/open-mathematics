"""Extra polynomial arithmetic tests shared by the two dispatchers.

A missing conclusion always passes control to the caller. An upper bound
and a witness may leave undecided counts strictly between them.
"""
from dataclasses import dataclass
from itertools import chain

import degree_profiles
import displacement
import interlaced_columns
import inverse_areas
import pumping
import reflected_crossings
import sample_certificate
import sample_split
import saturated_lines
import scale_bounds
import shifted_walls
import split_patterns
import sweep_bounds
import uniform_walls
import width_threshold
from cyclic import Array, Grid, normalized, verify_array, verify_grids
from paper_grids import paper_grids
from three_grid_lower import lower_grids
from waste_kernel import LARGE_WALL, large_wall_bound

import face_lanes
from packet_limits import decide_unequal


def large_pallet(A, B, a, b, n):
    """Apply the large-wall bounds to the original five integers."""
    for module, proof in ((uniform_walls, "uniform one-tile bound"),
                          (pumping, "inverse distance bound")):
        answer = module.classify(A, B, a, b, n)
        if answer is not None:
            return answer, proof if answer else "rounded bar bound", None
    answer = large_wall_bound(A, B, a, b, n)
    if answer is not None:
        return answer, "large-wall waste bound" if answer else "waste or tiling obstruction", None
    return None


def additional(A, B, a, b, n):
    """Return (decision, proof, data) or None. All inputs are original."""
    args = A, B, a, b, n
    for module, name in ((width_threshold, "width threshold"),
                         (shifted_walls, "two shifted walls"),
                         (interlaced_columns, "interlaced columns"),
                         (sweep_bounds, "two sweeps")):
        hi, plan = module.bounds(A, B, a, b)
        if hi is not None and n > hi:
            return False, name, None
        if plan is not None and n <= plan.count:
            if not module.verify(*args, plan):
                raise ArithmeticError(f"{name} certificate failed")
            return True, name, plan
    if shifted_walls.excluded(*args):
        return False, "shifted wall obstruction", None
    z = displacement.bounds(A, B, a, b)
    if z is not None:
        if n > z.upper:
            return False, z.proof, None
        if n <= z.lower:
            if not displacement.verify(*args, z.plan):
                raise ArithmeticError("displacement certificate failed")
            return True, z.plan.method, z.plan
    q = reflected_crossings.decide(*args)
    if q is False:
        return False, "reflected crossing obstruction", None
    if q is not None:
        if q.n != n:
            raise ArithmeticError("wrong reflected count")
        return True, "reflected crossings", (q.R, q.T, q.d, q.e, q.transpose)
    answer, name = inverse_areas.classify(*args)
    if answer is not None:
        plan = inverse_areas.three_witness(*args) if answer else None
        if plan is not None and not inverse_areas.verify_three(*args, plan):
            raise ArithmeticError("three-area certificate failed")
        return answer, name, plan
    grids = lower_grids(*args)
    if grids is not None:
        return True, "three grids below the two-period threshold", grids
    grids = paper_grids(*args)
    if grids is not None:
        return True, "thirteen grids from the A-series packing", grids
    if min(A, B) < max(a, b):
        return None  # the dispatchers already handled the one-orientation case
    proof = scale_bounds.positive_pair(*args)
    if proof is not None:
        if not scale_bounds.verify_pair(*args, proof):
            raise ArithmeticError("scale exclusion failed")
        return False, "incompatible orientation counts", proof
    return _split_bounds(*args)


# Bound the orientation interval and each inclusive degree interval
# before entering the finite searches.
DEGREE_LIMIT = 256
SATURATION_CUTOFF = 32
# A failed sample split is already conclusive. Finding a portable small
# subsystem entails extra integer programs and is optional on large inputs.
SPARSE_BITS = 32


@dataclass(frozen=True)
class ArrayPlan:
    """A cyclic array at the origin, plus one to three exterior grids."""

    array: Array
    grids: tuple[Grid, ...]


def verify_array_plan(A, B, a, b, n, plan):
    """Check the aggregate geometry, using original inputs and gcd units."""
    _, _, u, v, _ = normalized(A, B, a, b, n)
    if (type(plan) is not ArrayPlan or type(plan.grids) is not tuple
            or not 1 <= len(plan.grids) <= 3):
        return False
    z = plan.array
    if not (verify_array(A, B, a, b, 1, z)
            and verify_grids(A, B, a, b, 1, plan.grids)):
        return False
    if any(g.x < z.width and g.y < z.height for g in plan.grids):
        return False
    count = sum(g.columns*g.rows for g in plan.grids)
    return z.area_covered + count*u*v >= n*u*v


def _pattern(A, B, a, b, n):
    """Recognize the family at the normalized area floor, even for lower n."""
    W, H, x, y, _ = normalized(A, B, a, b, n)
    u, v = sorted((x, y))
    top = W*H//(u*v)
    if not top or n > top:
        return None
    key = A, B, a, b, top
    f = split_patterns.recognize(*key)
    if f is not None:
        if not f.size:
            if n > f.optimum:
                return False, "rectangular split boundary", None
            grids = next(iter(f.boundary().values()))
            if not verify_grids(A, B, a, b, n, grids):
                raise ArithmeticError("boundary grid certificate failed")
            return True, "rectangular split boundary", grids

        # At rank zero all optional squares have vertical tiles. Merge them
        # into grids above and beside the base, regardless of M and N.
        z = Array(1, f.s, f.t*v, f.t*u, v, u)
        grids = [Grid(0, z.height, u, v, v+f.t, f.N*u-1)]
        if f.M > 1:
            grids.extend((Grid(z.width, 0, v, u, (f.M-1)*u, f.s),
                          Grid(z.width, f.s*u, u, v, (f.M-1)*v, f.N*u)))
        plan = ArrayPlan(z, tuple(grids))
        name = "rectangular split array"
    else:
        f = split_patterns.recognize_endpoints(*key)
        if f is None:
            return None
        layout = f.layout(f.counts[0])
        if layout is None or layout.transpose:
            raise ArithmeticError("missing first endpoint")
        plan = ArrayPlan(layout.array, (layout.top,))
        name = "endpoint split array"
    if not verify_array_plan(A, B, a, b, n, plan):
        raise ArithmeticError("split array certificate failed")
    return True, name, plan


def _degree_exclusion(args, candidate):
    """Exclude every original orientation that survives the scale interval."""
    interval = scale_bounds.orientations(*args)
    if interval is None:
        # positive_pair already handled an empty interval.
        raise ArithmeticError("scale tests disagree")
    lo, hi = interval
    if hi-lo+1 > DEGREE_LIMIT:
        return False
    # Try the known partition survivor first. Many inputs stop here.
    order = range(lo, hi+1)
    if lo <= candidate <= hi:
        order = chain((candidate,), range(lo, candidate), range(candidate+1, hi+1))
    for k in order:
        if k != candidate and not saturated_lines.partition_fits(
                *args, k, cutoff=SATURATION_CUTOFF):
            continue
        axes = degree_profiles._case(*args, k)
        if not axes:
            # Single orientation and square cases cannot yield an exclusion.
            return False
        for data, _ in degree_profiles._ordered(axes, args[-1], k):
            left, right = degree_profiles._candidate_range(*data)
            if right-left+1 > DEGREE_LIMIT:
                return False
        if degree_profiles.finite_witness(*args, k, short=True) is not None:
            return False
    return True


def _sample_proof(args):
    """Return a checked three-group rejection certificate on small inputs."""
    if max(normalized(*args)).bit_length() > SPARSE_BITS:
        return None
    board = sample_split._board(*args)
    # Often all nonzero-ratio rows already fit in the 32 slots per branch.
    # Ratio zero is implicit. Avoid a separate integer program per deletion.
    proof = None
    if board.systems:
        groups = tuple(() if branch is None else
                       tuple(code for code in branch[1] if code[-1])
                       for branch in sample_certificate._branches(board, args[-1]))
        if all(len(group) <= 32 for group in groups):
            proof = groups
    if proof is None:
        proof = sample_certificate.exclusion(*args)
    if proof is None or not sample_certificate.verify(*args, proof):
        raise ArithmeticError("joint sample certificate failed")
    return proof


def _split_bounds(A, B, a, b, n):
    """Only a proved construction can give a positive answer."""
    args = A, B, a, b, n
    result = _pattern(*args)
    if result is not None:
        return result
    reduced = normalized(*args)
    lane = face_lanes.decide(*reduced)
    if lane is not None:
        return lane.fits, "packet lane threshold", lane
    unequal = decide_unequal(*reduced)
    if unequal is not None:
        return unequal.fits, "nine and four packets", unequal
    k = sample_split.split(*args)
    if k is None:
        return False, "no common sampled split", _sample_proof(args)
    if not saturated_lines.partition_fits(*args, k, cutoff=SATURATION_CUTOFF):
        k = saturated_lines.split(*args, cutoff=SATURATION_CUTOFF)
        if k is None:
            return False, "saturated line obstruction", None
    if _degree_exclusion(args, k):
        return False, "incompatible degree profiles", None
    return None
