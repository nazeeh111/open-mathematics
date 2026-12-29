"""Short chain witnesses. Inputs to the constructors use normalized units."""

from dataclasses import dataclass
from math import gcd

from chain_records import Move, Node, Reader, _split


@dataclass
class _Class:
    """One sign. Each pair has u >= base and v in one of two intervals."""

    base: int
    high: int
    modulus: int
    ordinary: int = 0
    wrapped: int = 0
    excess: int = 0
    surplus: int = 0  # sum of v minus the lower endpoints

    def add(self, u, v, count):
        self.excess += (u - self.base) * count
        if v < 0:
            self.wrapped += count
            self.surplus += (v % self.modulus) * count
        else:
            self.ordinary += count
            self.surplus += v * count

    def transfer_from(self, opposite):
        room = (
            self.ordinary * self.high + self.wrapped * (self.modulus - 1) - self.surplus
        )
        amount = min(room, opposite.excess)
        opposite.excess -= amount
        self.surplus += amount

    def pairs(self):
        """Yield (u,v,multiplicity) without visiting each copy."""
        remaining = self.surplus
        extra = self.excess
        for n, lo, hi in (
            (self.ordinary, 0, self.high),
            (self.wrapped, -self.modulus, -1),
        ):
            if not n:
                continue
            # Maximize v at the unique pair receiving all excess u.
            if extra:
                top = min(remaining, hi - lo)
                yield self.base + extra, lo + top, 1
                extra = 0
                remaining -= top
                n -= 1
            if n:
                take = min(remaining, n * (hi - lo))
                value, r = divmod(take, n)
                yield self.base, lo + value, n - r
                if r:
                    yield self.base, lo + value + 1, r
                remaining -= take


def compact(a, b, node):
    """At most six move types. The input must have no child references."""
    W, H = node.width, node.height
    Reader(W, H, a, b, (node,))
    a, b = sorted((a, b), reverse=node.swap)
    f, _ = _split(W, b, a)
    d, _ = _split(H, a, b)
    plus = _Class((f * b + a - 1) // a, d * a // b, a)
    minus = _Class((d * a + b - 1) // b, f * b // a, b)
    for m in node.moves:
        if m.u * a >= f * b and d * a >= m.v * b:
            plus.add(m.u, m.v, m.copies)
        else:
            minus.add(m.v, m.u, m.copies)
    plus.transfer_from(minus)
    minus.transfer_from(plus)

    moves = []
    for group in (plus, minus):
        for u, v, count in group.pairs():
            if u == 0 and v in (0, -group.modulus):
                continue  # Both adjusted demands and gap area are zero.
            x, y = (u, v) if group is plus else (v, u)
            moves.append(Move(x, y, count))
    return Node(W, H, tuple(moves), node.swap)


def pure(a, b, m, H):
    """Best recursive chain on width m*a < a*b when H has a filling."""
    if min(a, b, m, H) <= 0 or gcd(a, b) != 1 or m >= b:
        raise ValueError("outside the pure-width case")
    d, T = _split(H, a, b)
    k = d * a // b
    if T >= k:
        moves = (Move(m, k),)
        if T > k:
            moves += (Move(0, T - k),)
        return Node(m * a, H, moves, a > b)
    if not T:
        return Node(m * a, H, (Move(m, 0),), a > b)
    slots = d // ((T * b + a - 1) // a)
    y, r = divmod(d, slots)
    moves = (Move(0, y, slots - r),)
    if r:
        moves += (Move(0, y + 1, r),)
    return Node(m * a, H, moves, a < b)
