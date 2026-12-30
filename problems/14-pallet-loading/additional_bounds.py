"""Extra polynomial arithmetic tests shared by the two dispatchers.

A missing conclusion always passes control to the caller. An upper bound
and a witness may leave undecided counts strictly between them.
"""
from dataclasses import dataclass
from itertools import chain

import central_hits
import all_walks
import band_repeats
import cover_bounds
import cover_prices
import even_layers
import residue_schedule
import wide_windings
import exact_rounds
import layered_flows
import odd_layers
import repeated_blocks
import two_track_reader
import winding_two
import marked_prices
import round_prices
import short_covers
import track_bounds
import track_stretch_code
import crossed_slots
import crossing_times
import general_lanes
import packet_rounds
import profile_tall
import three_free
import two_deficit
import unique_deficit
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
from packing_readers import read_cases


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


def central_case(A, B, a, b, n):
    """Test the central-residue theorem. Restore original axes in the grids."""
    plan = central_hits.bounds(A,B,a,b)
    if plan is None:
        return None
    if n > plan.upper:
        return False, "central residue bound", plan
    if not plan.exact:
        return None
    if not central_hits.verify(A,B,a,b,n,plan):
        raise ArithmeticError("central residue certificate failed")
    if plan.small_witness:
        gs = tuple(Grid(*g) for g in central_hits.grids26(A,B,a,b))
        if not verify_grids(A,B,a,b,n,gs):
            raise ArithmeticError("central grid certificate failed")
        return True, "26 central grids", gs
    return True, "central residue schedule", plan


def small_waste(A, B, a, b, n):
    """Use actual, uncompacted normalized walls. Free vacancies have no location data."""
    W,H,u,v,_ = key = normalized(A,B,a,b,n)
    k = W*H-n*u*v
    if k == 2:
        grids = two_deficit.two_deficit(*key)
        if grids is None:
            return False, "two vacancies", None
        boxes = tuple(Grid(*g) for g in grids)
    elif k == 3:
        answer = three_free.solve_three(*key)
        if answer.status != "integral":
            return False, "three vacancies", None
        if not three_free.verify(*key,answer):
            raise ArithmeticError("three-vacancy construction failed")
        boxes = tuple(Grid(x,y,c,d,w//c,h//d) for x,y,w,h,c,d,_ in answer.arrays)
    elif k == 4 and min(u,v)==5 and max(u,v)%5==3:
        # Theorem 1.2 of three-units. Each further strip contributes H tiles.
        long = max(u,v)
        if min(W,H)==5*long-4 and (max(W,H)+1)%(5*long)==0 and max(W,H)+1>=10*long:
            return False, "four-vacancy obstruction", None
        return None
    else:
        return None
    if not verify_grids(A,B,a,b,n,boxes):
        raise ArithmeticError("free-vacancy certificate failed")
    return True, "two vacancies" if k==2 else "three vacancies", boxes


@dataclass(frozen=True)
class TallWitness:
    """The four-trial reader in normalized units, with a choice of axes."""

    transpose: bool
    plan: profile_tall.Plan

    def tile(self, index):
        x,y,w,h = self.plan.tile(index)
        if self.transpose:
            x,y,w,h = y,x,h,w
        return Grid(x,y,w,h,1,1)


def verify_tall(A,B,a,b,n,witness):
    W,H,u,v,_ = normalized(A,B,a,b,n)
    if type(witness) is not TallWitness or type(witness.transpose) is not bool:
        return False
    if witness.transpose:
        W,H = H,W
    return profile_tall.verify(W,H,u,v,n,witness.plan)


def other_layers(A, B, a, b, n):
    """Upper or matching bounds using many selected layers."""
    args = A,B,a,b,n
    # Some tests give a strict upper bound without providing a matching
    # layout. A request in the intervening interval passes to the next test.
    for reader,name in ((winding_two, "two turns on the residue circle"),
                        (wide_windings, "several turns on the residue circle"),
                        (layered_flows, "layered residue"),
                        (all_walks, "joint walk prices")):
        plan = reader.bounds(A,B,a,b)
        if plan is None:
            continue
        if n > plan.upper:
            return False, name+" bound", plan
        if reader in (winding_two,wide_windings):
            if n > plan.lower:
                continue
        elif not plan.exact:
            continue
        if not reader.verify(*args,plan):
            raise ArithmeticError("residue layout certificate failed")
        return True, name+" layout", plan
    return None


def packet_tests(A, B, a, b, n):
    """Every verifier takes all five physical inputs. Keep the axis flag."""
    args = A,B,a,b,n
    comparison = exact_rounds.recognize(*args)
    if comparison is not None:
        if not exact_rounds.verify(*args, comparison):
            raise ArithmeticError("exact strip certificate failed")
        return n <= comparison.values[-1], "four strip optima", comparison
    odd = odd_layers.recognize(*args)
    if odd is not None:
        if not odd_layers.verify(*args,odd):
            raise ArithmeticError("odd-layer certificate failed")
        return n < odd.target, "odd layers", odd
    even = even_layers.recognize(*args)
    if even is not None:
        if not even_layers.verify(*args,even):
            raise ArithmeticError("even-layer certificate failed")
        return n < even.target, "even layers", even
    size = track_stretch_code.exact_family(*args)
    if size is not None:
        return n <= size, "stretched stacks and exchange", size
    for reader,name in ((packet_rounds, "packet rounds"),
                        (general_lanes, "staggered rows"),
                        (two_track_reader, "two exceptional tracks"),
                        (short_covers, "short intervals"),
                        (cover_prices, "majority of tall rows"),
                        (band_repeats, "repeated bands"),
                        (track_bounds, "track bound")):
        decision = reader.decide(*args)
        if decision is not None:
            checker = cover_bounds if reader is cover_prices else reader
            if decision.fits and not checker.verify(*args,decision.witness):
                raise ArithmeticError("packet certificate failed")
            return decision.fits, name, decision.witness
    blocks = repeated_blocks.decide(*args)
    if blocks is not None:
        ok, code = blocks
        if ok and repeated_blocks.read(*args,code) is None:
            raise ArithmeticError("repeated block certificate failed")
        return ok, "nine repeated blocks", code
    plateau = track_stretch_code.plateau(*args)
    if plateau is not None:
        ok, code = plateau
        if ok and track_stretch_code.read(*args,code) is None:
            raise ArithmeticError("stretched track certificate failed")
        return ok, "stretched tracks", code
    dual = round_prices.prices(*args)
    if dual is not None:
        if not round_prices.verify(*args,dual):
            raise ArithmeticError("row price certificate failed")
        return False, "marked row prices", dual
    return None


def order_tests(A, B, a, b, n):
    """Additional decisions for the two wall orders. None is inconclusive."""
    args = A,B,a,b,n
    W,H,u,v,_ = normalized(*args)
    for reader,name in ((crossing_times, "crossing times"),
                        (residue_schedule, "three-layer schedule")):
        crossing = reader.decide(*args)
        if crossing is False:
            return False, name, None
        if crossing is not None:
            if not reader.verify(*args,crossing):
                raise ArithmeticError("crossing certificate failed")
            return True, name, crossing
    for test in (other_layers, packet_tests):
        found = test(*args)
        if found is not None:
            return found
    for x,y,flip in ((W,H,False),(H,W,True)):
        count,plan = profile_tall.bounds(x,y,u,v)
        if count is not None:
            if n>count:
                return False, "one tall tile per full column", None
            witness = TallWitness(flip,plan)
            if not verify_tall(*args,witness):
                raise ArithmeticError("four-trial certificate failed")
            return True, "one tall tile per full column", witness
    if 0 < W*H-n*u*v < min(u,v):
        # Both tests use the original, unshortened wall profiles.
        try:
            crossed = crossed_slots.decide(*args)
        except ValueError:
            crossed = None
        if crossed is not None:
            return crossed, "crossed residue positions", None
        for x,y in ((W,H),(H,W)):
            try:
                found = unique_deficit.solve(x,y,u,v,n)
            except ValueError:
                continue
            return found is not None, "unique height and divisible factors", None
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
    return _split_bounds(*args) or read_cases(*args)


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
    result = small_waste(*args)
    if result is not None:
        return result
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
    result = order_tests(*args)
    if result is not None:
        return result
    k = sample_split.split(*args)
    if k is None:
        return False, "no common sampled split", _sample_proof(args)
    if not saturated_lines.partition_fits(*args, k, cutoff=SATURATION_CUTOFF):
        k = saturated_lines.split(*args, cutoff=SATURATION_CUTOFF)
        if k is None:
            return False, "saturated line obstruction", None
    if _degree_exclusion(args, k):
        return False, "incompatible degree profiles", None
    proof = marked_prices.find(*args)
    if proof is not None:
        if not marked_prices.verify(*args,proof):
            raise ArithmeticError("optimized mark certificate failed")
        return False, "optimized mark prices", proof
    return None
