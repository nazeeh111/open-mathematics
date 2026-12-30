"""Chains at a pair of complementary vacancy tables.

The order of the pallet axes is chosen so W,H have residues (1,t) mod a
and (-t,-1) mod b=a+2. Tile lengths are normalized. The two signs are
positive at a, negative at b. This is a class decision, not a complete
solver for the unrestricted five-integer question.
"""

from dataclasses import dataclass

from chain_cuts import Cut, Reader, Repeat, Strip, encode, verify
from chain_records import Move, Node
from cyclic import normalized


def _check(ok):
    if not ok:
        raise ValueError("outside the complementary pair conditions")


def _dimensions(a, t, p, q, i, j):
    """State i,j has signs 1-2*j modulo a and 2*i-1 modulo b."""

    b = a + 2
    va, vb = 1 - 2*j, 2*i - 1
    f = (va*((a+1)//2)) % a
    d = (vb*((b-1)//2)) % b
    r = (t*vb*((b-1)//2)) % b
    z = (t*va*((a+1)//2)) % a
    return f*b + r*a + p*a*b, d*a + z*b + q*a*b


def board(a, t, p, q):
    """Normalized five fields for a request at the area floor."""

    _check(all(type(x) is int for x in (a, t, p, q)))
    _check(a >= 3 and a % 2 and 1 <= t <= a-2 and min(p, q) >= 0)
    w, h = _dimensions(a, t, p, q, 0, 0)
    return w, h, a, a+2, w*h//(a*(a+2))


def _blocks(p, q):
    """Capacity from one row of groups of widths 2 and 3."""

    if p < 2 or q < 2:
        return 0
    return 2*((p//2-p%2)*(q//2) + (p%2)*(2*q//3))


def _best(p, q):
    _check(type(p) is type(q) is int and min(p, q) >= 0)
    m = min(p, q)
    candidates = ((2*m+1, m, False), (1+_blocks(p, q), 0, False),
                  (1+_blocks(q, p), 0, True))
    # On a tie, minimize repetitions of the middle node at the even endpoint.
    return max(candidates, key=lambda c: (c[0], c[1], c[2] == (q < p)))


def capacity(p, q):
    """Largest allowed t before imposing the extra bound t <= a-2."""

    return _best(p, q)[0]


def _word(a, t, p, q, transpose):
    """Use the area floor when possible. Otherwise try one fewer."""

    b = a + 2
    v, r, flip = _best(p, q)
    X, Y = (q-r, p-r) if flip else (p-r, q-r)
    records = []

    def node(count, x, y, i, j, moves):
        w, h = _dimensions(a, count, x, y, i, j)
        records.append(Node(w, h, tuple(moves)))
        return len(records)-1

    def empty(i, n):
        # State 00 has negative gaps, state 11 positive gaps.
        return Move((b+1)//2-i, (a+1)//2-i, n)

    def arrow(i, j, sign, child, copies):
        child_board = records[child]
        f, d = ((1-2*j)*((a+1)//2)) % a, ((2*i-1)*((b-1)//2)) % b
        u, rem1 = divmod(f*b + sign*child_board.width, a)
        w, rem2 = divmod(d*a - sign*child_board.height, b)
        assert rem1 == rem2 == 0
        return Move(u, w, copies, child)

    def group(units, k):
        # A group has 2*units vacancies. Its terminal panels have 2 or 4.
        fours = 0 if k == 2 else units//2
        twos = units - 2*fours
        height = 3*fours + 2*twos
        assert 0 < height <= Y
        moves = []
        i, j = int(flip), int(not flip)
        for count, total in ((twos, 2), (fours, 4)):
            if count:
                leaf = node(total, total//2-1, total//2-1, 1, 1, (empty(1, total),))
                moves.append(arrow(i, j, 1 if flip else -1, leaf, count))
        x, y = (height-1, k-1) if flip else (k-1, height-1)
        return node(2*units, x, y, i, j, moves)

    moves = []
    if t <= v:
        direct = min(t, 2*r + t%2)
        if direct:
            moves.append(empty(0, direct))
        units = (t-direct)//2
        if units:
            assert min(X,Y) >= 2
            for k, limit, size in ((2, X//2-X%2, Y//2), (3, X%2, 2*Y//3)):
                count = min(limit, units//size)
                rem = min(units-count*size, size-1) if count < limit else 0
                for copies, piece in ((count, size), (int(rem > 0), rem)):
                    if copies:
                        idx = group(piece, k)
                        moves.append(arrow(0, 0, -1 if flip else 1, idx, copies))
                        units -= copies*piece
            assert units == 0
    elif q >= 1:
        m = (a+1)//2
        if t % 2:
            delta = t-2
            moves = [Move((1+delta)//2, m), Move(m+1, a+(1+delta)//2)]
        else:
            w,h = _dimensions(a, t, p, q, 0, 0)
            r = t//2
            height = (m-1+r)*b
            row = Strip(height,w,True)
            rest = Node(h-height,w,(Move(m+1,m,1),))
            cut = Cut(h,w,(Repeat(0),Repeat(1)),True)
            return encode((row,rest,cut),not transpose)
    else:
        return None
    node(t, p, q, 0, 0, moves)
    return encode(tuple(records), transpose)


@dataclass(frozen=True, slots=True)
class Result:
    """An exact threshold for the area floor in the class.

    'upper' applies to constructions by recursive chains, cuts and trims.
    'lower' comes from the returned bit string. A missing word gives zero.
    A lower bound is valid for all packings, including real translates.
    """

    a: int
    t: int
    p: int
    q: int
    threshold: int
    transpose: bool
    upper: int
    lower: int
    bits: str | None

    def class_answer(self, n):
        _check(type(n) is int and n >= 1)
        if n <= self.lower:
            return True
        if n > self.upper:
            return False
        return None


def bounds(A, B, u, v):
    """Return class bounds in this family and None outside it."""

    W, H, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    if a < 3 or a % 2 != 1 or b != a+2:
        return None
    P = a*b
    for w, h, transpose in ((W, H, False), (H, W, True)):
        t = h % a
        if not 1 <= t <= a-2:
            continue
        x, y = _dimensions(a, t, 0, 0, 0, 0)
        p, rx = divmod(w-x, P)
        q, ry = divmod(h-y, P)
        if min(p, q) < 0 or rx or ry:
            continue
        cap = capacity(p, q)
        upper = w*h//P - int(t > cap)
        bits = _word(a, t, p, q, transpose)
        lower = Reader.from_bits(A, B, u, v, bits).count if bits else 0
        if bits:
            if lower != upper or not verify(A, B, u, v, lower, bits):
                raise ArithmeticError("packing reconstruction failed")
        return Result(a, t, p, q, cap, transpose, upper, lower, bits)
    return None
