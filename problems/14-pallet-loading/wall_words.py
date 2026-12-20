"""Selected-row phases, lattice tests and width reduction for a given count.

The reduction in this module is specific to the requested count. It does
not imply a recurrence for the unrestricted optimum. Coordinates and
grids of the smaller board are normalized, with the longer wall first.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized, verify_grids
from distant import _compact
from grid_kernel import best_k
from mixed_strip import SearchLimit, _capped_power
from period import WidthReduction, reduce_width
from signed_bands import Strip
from thin import floor_sum
from turns import _min_residue


def reduced_word(labels, k):
    """Runs of the unique word after deleting k equal consecutive letters."""
    if type(k) is not int or k < 1:
        raise ValueError("positive number of selected residues required")
    stack = []
    for letter in labels:
        n = 1
        if stack and stack[-1][0] == letter:
            n += stack.pop()[1]
        if n < k:
            stack.append((letter, n))
    return tuple(stack)


def align(left, right, a):
    """Stretch binary pieces so the left is everywhere at most the right.

    Return two lists of multiplicities for the input positions. No stretched
    list is built. All increases are nonnegative multiples of a.
    """
    if (type(a) is not int or a < 1 or not left or not right or
            set(left) != set(right) or not set(left) <= {0, 1} or
            left[0] != right[0] or left[-1] != right[-1] or
            (len(left)-len(right)) % a):
        raise ValueError("incompatible pieces")
    if left[0] and left[-1] and 0 in left:
        y, x = align(tuple(1-v for v in right), tuple(1-v for v in left), a)
        return x, y
    x, y = [1]*len(left), [1]*len(right)

    def hold(seq, i, length):
        if length > 0:
            seq[i] += ((length+a-1)//a)*a

    if left[0] != left[-1]:
        if not left[0]:
            hold(x, 0, len(right))
        else:
            hold(y, 0, len(left))
    elif not left[0] and 1 in left:
        j = right.index(1)
        hold(x, 0, j)
        hold(y, j, sum(x))
    d = sum(x)-sum(y)
    hold(x, -1, -d)
    hold(y, -1, d)
    return tuple(x), tuple(y)


def _pairs(a, b, m, F, k, L, z, tau, limit):
    """Number of (G,t) in the negative-sign test with 0 <= t <= limit."""
    den = z*L+k*tau
    low = max(0, -((-tau*(m*L-k*F))//den))
    if low > limit:
        return 0
    r = pow(b, -1, a)
    n = limit-low+1
    x, y = tau*r+z, k-L*r
    upper = floor_sum(n, tau*a, x, x*low)
    neg_lower = floor_sum(n, L*a, y, y*low+k*F-L*m)
    return n+upper+neg_lower


def slope_floor(a, b, beta, m, F):
    """Least nonnegative t passing the two negative-sign slope inequalities.

    This is a necessary test when clean samples of both kinds exist.
    """
    if (not all(type(i) is int for i in (a, b, beta, m, F))
            or not (1 <= beta < m <= a < b and 0 < F < b)
            or gcd(a, b) != 1 or (m*b-F) % a):
        raise ValueError("invalid negative height")
    L, k = _min_residue(b, 0, a, 1, beta)
    tau, z = _min_residue(-b, 0, a, 1, m-1)
    # G=0, t a sufficiently large multiple of a is feasible.
    low, high = -1, m*a
    while high-low > 1:
        mid = (low+high)//2
        if _pairs(a, b, m, F, k, L, z, tau, mid):
            high = mid
        else:
            low = mid
    return high


def _ordinary_floor(t, beta, e):
    """A lower bound on mu under e < b-D-F."""
    b, a, m = t.b, t.a, t.S-beta
    if not (0 < beta < m <= a and e < t.D):
        return 0
    if t.sign < 0:
        return slope_floor(a, b, beta, m, t.F)
    if t.D >= a or e >= a-t.D or m >= a:
        return 0
    L, k = _min_residue(-b, 0, a, 1, beta)
    tau, z = _min_residue(b, 0, a, 1, beta)
    p = _min_residue(-b, 0, a, 1, m)[0]
    den = z*L+k*tau
    return max(0, min(p, -((-tau*(m*L-k*t.F))//den)))


def _limit(t, e):
    """Clip the three-stage cutoff with no giant powers."""
    b, D, a, S = t.b, t.D, t.a, t.S
    P, bound = 10+a+S+t.F+e, t.Q
    T = 0
    for _ in range(3):
        N = _capped_power(100*P**4*(T+1), 1000*P**3, bound)
        J = N+e+2
        if J >= bound:
            return bound
        M = _capped_power(100*(J+P+1), 100*(S+1), b)
        top = min(b, T+M+1)
        if not any(T < n <= top for n in (D, b-D)):
            # With both parts fixed use the independent width period.
            return J if max(D, b-D) > T else bound
        T = top
    raise ArithmeticError("three intervals cannot each contain a part")


@dataclass(frozen=True)
class WordCore:
    board: Strip
    flip: bool
    alpha: int
    beta: int
    n: int
    excess: int
    mu_floor: int
    core: WidthReduction

    @property
    def need(self):
        return max(0, self.n-self.core.tile_credit)

    @property
    def grid_cap(self):
        q = 1+self.core.width//self.board.b+self.core.height//self.board.b
        return min(self.need, 200*q**3*(q+1)**2*(6+2*q*q))


def word_core(A, B, u, v, n):
    """Return the decision reduction or None outside its hypotheses.

    This covers the unique height sum case with positive remainders,
    requested waste strictly below the other product, and excess at
    most one above a proved sample lower bound. The returned core may
    still be very large. An unchanged width is allowed.
    """
    normalized(A, B, u, v, n)
    W, H, a, b, flip = _compact(A, B, u, v)
    if not (1 < a < b <= H and W % b and H % b):
        return None
    sign = 1 if W % b+H % b <= b else -1
    t = Strip(W, H, a, b, sign)
    e, rem = divmod(W*H-a*b*n-t.product, b)
    alpha = H*pow(a, -1, b) % b
    beta = (H-alpha*a)//b
    if rem or not (alpha and 0 <= beta < a and 0 <= e < b-t.D-t.F):
        return None
    lower = _ordinary_floor(t, beta, e)
    if e > lower+1:
        return None
    count = max((t.Q-_limit(t, e))//a, reduce_width(W, H, a, b).removed_periods)
    core = WidthReduction(W-count*a*b, H, a*b, count)
    return WordCore(t, flip, alpha, beta, n, e, lower, core)


def restore_core(A, B, u, v, n, grids):
    """Check a core witness, restore the omitted strip, replay the input."""
    p = word_core(A, B, u, v, n)
    if p is None or type(grids) is not tuple:
        raise ValueError("expected a grid tuple and an applicable reduction")
    a, b = p.board.a, p.board.b
    w, h, k = p.core.width, p.core.height, p.core.removed_periods
    if (p.need and not verify_grids(w, h, a, b, p.need, grids)) or (not p.need and grids):
        raise ValueError("invalid or insufficient core grids")
    result = list(grids)
    if k:
        result.append(Grid(w, 0, b, a, a*k, p.alpha))
        if p.beta:
            result.append(Grid(w, p.alpha*a, a, b, b*k, p.beta))
    if p.flip:
        result = [Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in result]
    out = tuple(result)
    if not verify_grids(A, B, u, v, n, out):
        raise ArithmeticError("full witness does not replay")
    return out


def two_turns(A, B, u, v):
    """Seven grids on the example with a dividing b+1, in the input axes."""
    w, h, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    if not (4 <= a < b and (b+1) % a == 0):
        return None
    d = (b+1)//a
    for flip, W, H in ((False, w, h), (True, h, w)):
        j, rem = divmod(W-3*b-1, a*b)
        if H != 4*b+3 or j < 0 or rem:
            continue
        grids = (
            Grid(0, 0, b, a, 2, d),
            Grid(2*b+1, b, b, a, 1+a*j, d),
            Grid(0, b+1, b, a, 1, 2*d),
            Grid(b+1, 2*b+1, b, a, 2+a*j, 2*d),
            Grid(0, 3*(b+1), a, b, d, 1),
            Grid(b, b+1, a, b, d, 1),
            Grid(2*b, 0, a, b, d+b*j, 1),
        )
        if flip:
            grids = tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in grids)
        if not verify_grids(A, B, u, v, 12*d+(4*b+3)*j, grids):
            raise ArithmeticError("two-exchange replay")
        return grids
    return None

def word_grids(A, B, u, v, n, *, max_grids=2):
    """Search the indicated core. A return value of None proves exclusion.

    Raise SearchLimit on an inconclusive bounded search. With max_grids=None
    this exhausts the proved cap and can be prohibitively expensive.
    """
    args = A, B, u, v, n
    p = word_core(*args)
    if p is None:
        raise ValueError("outside the selected-row reduction")
    if max_grids is not None and (type(max_grids) is not int or max_grids < 0):
        raise ValueError("nonnegative cap or None required")
    if p.mu_floor > p.excess:
        return None
    k = p.grid_cap if max_grids is None else min(p.grid_cap, max_grids)
    out = best_k(p.core.width, p.core.height, p.board.a, p.board.b, k)
    if sum(g.columns*g.rows for g in out) >= p.need:
        return restore_core(*args, out)
    if k < p.grid_cap:
        raise SearchLimit("inconclusive grid cap")
    return None
