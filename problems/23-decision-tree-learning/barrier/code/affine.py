"""Affine row tables and the local map from Lemma 5.8.

Equations have the form (mask, rhs), for a binary inner product.
These finite checks work with bit positions increasing from the low end.
"""

from dataclasses import dataclass

from reduction import RowCode, Target, bits


def _remainder(a, b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def _irreducible(m):
    for poly in range((1 << m) + 1, 2 << m, 2):
        if all(_remainder(poly, p) for p in range(2, 2 << (m//2))):
            return poly
    raise ArithmeticError("no field modulus")


def affine_code(b: int):
    """Color by the first b coordinates of the product in GF(2^(4b))."""
    if b <= 0:
        raise ValueError("positive table strength required")
    m = 4*b
    modulus = _irreducible(m)

    def color(u, v):
        raw = 0
        for i in bits(v):
            raw ^= u << i
        return _remainder(raw, modulus) & ((1 << b)-1)

    table = tuple(color(u, v) for v in range(1 << m) for u in range(1 << m))
    canonical = tuple(1 | (i << m) for i in range(1 << b))
    return RowCode(8*b, b, 1 << b, table, canonical)


def parity(x):
    return x.bit_count() & 1


def echelon(n, equations):
    """Keep the leading (least) set bit as each equation's pivot."""
    rows = {}
    for mask, side in equations:
        if mask < 0 or mask.bit_length() > n or side not in (0, 1):
            raise ValueError("invalid affine equation")
        while mask:
            pivot = (mask & -mask).bit_length()-1
            if pivot not in rows:
                rows[pivot] = (mask, side)
                break
            basis, rhs = rows[pivot]
            mask ^= basis
            side ^= rhs
        if not mask and side:
            raise ValueError("empty affine cell")
    return rows


def solve(rows, free):
    """Back substitute, leaving all nonpivot bits as supplied."""
    y = free
    for i in sorted(rows, reverse=True):
        mask, rhs = rows[i]
        if parity(mask & y) != rhs:
            y ^= 1 << i
    return y


def guard_bits(target, j):
    return ((1 << target.guards)-1) << (
        target.nrows*target.code.length + j*target.guards)


def protected(target: Target, equations, x: int, header=None):
    """Return the refined affine cell containing x and the ordered marks.

    The default header is ceil(log2(32M)). A shorter explicit header is
    useful for small algebra checks outside the counting regime.
    """
    if not 0 <= x < (1 << target.n):
        raise ValueError("point outside the cube")
    if header is None:
        header = (32*len(target.terms)-1).bit_length()
    if not 1 <= header <= target.guards:
        raise ValueError("bad header length")
    equations = list(equations)
    if any(parity(mask & x) != side for mask, side in equations):
        raise ValueError("point outside the proposed cell")
    rows = echelon(target.n, equations)
    marks = []
    while True:
        pivots = sum(1 << i for i in rows)
        chosen = next((j for j in range(len(target.terms)) if j not in marks
                       and 2*(guard_bits(target, j) & pivots).bit_count() >= target.guards),
                      None)
        if chosen is None:
            return rows, tuple(marks)
        marks.append(chosen)
        for i in list(bits(guard_bits(target, chosen)))[:header]:
            equations.append((1 << i, (x >> i) & 1))
        rows = echelon(target.n, equations)
        if any(i not in rows for i in bits(pivots)):
            raise AssertionError("old pivot lost")


@dataclass(frozen=True)
class Isolation:
    active: int
    image: int
    saved: int


def isolate(target: Target, rows, marks, x: int):
    """Preserve the protected headings, solve the rows backwards.

    None records excluded points (or an instance outside the theorem's
    hypotheses without a surviving event). For a marked event, a guard
    must be fixed at zero on the entire refined cell. For an unmarked
    event, x needs at least one nonpivot zero guard.
    """
    if any(parity(mask & x) != rhs for mask, rhs in rows.values()):
        raise ValueError("point outside the refined cell")
    pivots = sum(1 << i for i in rows)
    for i in range(len(target.terms)):
        zero = guard_bits(target, i) & ~x
        if i in marks:
            # A pivot can depend on other bits. Test an actual fixed zero.
            if not any(_fixed(rows, u) for u in bits(zero & pivots)):
                return None
        elif not zero & ~pivots:
            return None
    for i, event in enumerate(target.terms):
        if i in marks or event.fixed & pivots:
            continue
        load = [target.row(pivots, j).bit_count() for j, _ in event.rows]
        if (all(c < target.code.strength for c in load)
                and sum(c > 0 for c in load) <= target.h):
            break
    else:
        return None
    y = (x & ~event.fixed) | event.ones
    width = target.code.length
    first = width*target.nrows
    y = solve({p: eq for p, eq in rows.items() if p >= first}, y)
    wanted = dict(event.rows)
    for j in reversed(range(target.nrows)):
        offset = width*j
        local = {p: rows[p] for p in range(offset, offset+width) if p in rows}
        if j not in wanted:
            y = solve(local, y)
            continue
        c = wanted[j]
        y &= ~(target.row_mask << offset)
        # A canonical word suffices on untouched rows.
        w = target.code.canonical[c]
        if not all(parity(mask & (y | (w << offset))) == rhs
                   for mask, rhs in local.values()):
            w = next((v for v, color in enumerate(target.code.table) if color == c
                      and all(parity(mask & (y | (v << offset))) == rhs
                              for mask, rhs in local.values())), None)
            if w is None:
                raise AssertionError("row table lacks an affine preimage")
        y |= w << offset
    if solve(rows, y) != y or (x ^ y) & ~pivots & ~event.support:
        raise AssertionError("invalid back substitution")
    if any(target.success(j, y) != (i == j) for j in range(len(target.terms))):
        raise AssertionError("a second event escaped")
    return Isolation(i, y, x & event.support)


def _fixed(rows, i):
    mask = 1 << i
    while mask:
        pivot = (mask & -mask).bit_length()-1
        if pivot not in rows:
            return False
        mask ^= rows[pivot][0]
    return True


def recover(target: Target, rows, record: Isolation):
    """Invert the map using only the original support bits and the cell."""
    mask = target.terms[record.active].support
    return solve(rows, (record.image & ~mask) | record.saved)
