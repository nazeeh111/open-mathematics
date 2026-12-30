"""Nine finite lane blocks for the 63/166 pallet threshold.

Only integer arithmetic is used. Call decide(A,B,a,b,n) on the original
integer data. A result of None is inconclusive. Positive witnesses encode
the choice of the axes followed by v,t,p,q. read and lookup verify a
certificate for the first n tiles, whether or not the price guard holds.
"""
from functools import lru_cache
from math import gcd
from typing import NamedTuple

WORDS = {
    "A": "00000000000",
    "B": "CCCCCCCCCCC",
    "C": "CCCCCCJJJJJ",
    "D": "JJJJJJJJJJJ",
    "E": "CCCCCKKKKKK",
    "F": "00000000088",
    "G": "KKKKKKKKKKK",
    "H": "AAAAAKKKKKK",
    "I": "00000008888",
    "J": "88888888888",
    "K": "CCCCKKKKKKK",
    "L": "00000000888",
    "M": "CCCCCJJJJJJ",
    "N": "999999BBBBB",
    "O": "CCCKKKKKKKK",
    "P": "9999999BBBB",
    "Q": "CCCCCCKKKKK",
    "R": "CCCEEEEEEEE",
    "S": "GKKKKKKKKKK",
    "T": "00004444444",
    "U": "55588888888",
    "V": "99999999999",
    "W": "99BBBBBBBBB",
    "X": "CKKKKKKKKKK",
    "Y": "00000000033",
    "Z": "FFFFKKKKKKK",
    "a": "CCCCCEEEEEE",
    "b": "AAAAABBBBBB",
    "c": "999999ABBBB",
    "d": "999999AAAAA",
    "e": "CCKKKKKKKKK",
    "f": "9999ABBBBBB",
    "g": "00000888888",
    "h": "66666888888",
    "i": "00000004888",
    "j": "FFFKKKKKKKK",
    "k": "CCCFKKKKKKK",
}

BLOCKS = {
    2: (
        1,
        "AB",
        (
            (139, 63), (279, 63), (318, 40),
        ),
    ),
    5: (
        2,
        "ABACD",
        (
            (139, 63), (219, 40), (279, 23), (292, 17), (318, 23),
        ),
    ),
    13: (
        5,
        "ABAAEBFGHIGJG",
        (
            (0, 40), (108, 11), (117, 1), (139, 11), (180, 17),
            (200, 11), (233, 12), (279, 23), (292, 5), (318, 35),
        ),
    ),
    21: (
        8,
        "ABAAKBLAGMNIAGOJIGGJG",
        (
            (0, 40), (96, 6), (139, 17), (180, 17), (187, 6),
            (200, 5), (233, 12), (266, 17), (279, 6), (292, 5),
            (318, 35),
        ),
    ),
    50: (
        19,
        "JGGIOGALPQGGGGAJIIJROSGAATUVWXGGALLVBKBKGAAAALBKAA",
        (
            (0, 27), (72, 13), (96, 7), (108, 13), (139, 3),
            (144, 7), (180, 10), (187, 3), (191, 1), (192, 2),
            (196, 1), (200, 4), (219, 6), (233, 6), (240, 7),
            (266, 10), (279, 6), (292, 11), (318, 29),
        ),
    ),
    79: (
        30,
        (
            "AAAABBBYAAAAAZKKaBBbILFAAAAAGGGOKKQBbcJIIIFAAAGGGGGOOK"
            "bJJJIIIAGGGGGGOJJJIGGGGJG"
        ),
        (
            (0, 30), (72, 10), (96, 6), (108, 5), (120, 9),
            (139, 3), (144, 3), (153, 4), (161, 5), (172, 3),
            (180, 2), (187, 6), (200, 5), (213, 4), (219, 1),
            (223, 5), (233, 2), (240, 12), (266, 5), (279, 6),
            (292, 10), (318, 30),
        ),
    ),
    108: (
        41,
        (
            "ABAAAAKBBBLAAAAAAGKKKBBBdILLAAAAAAGGGeKKKBBfdJgIILAAAA"
            "AGGGGGeOKKBfJJhIIiYAAGGGGGGOKbJJJIIIAGGGGGGOJJJIGGGGJG"
        ),
        (
            (0, 30), (72, 10), (96, 6), (108, 5), (120, 9),
            (139, 3), (144, 3), (153, 4), (161, 5), (172, 3),
            (180, 2), (187, 6), (200, 5), (213, 4), (219, 1),
            (223, 5), (233, 2), (240, 12), (266, 5), (279, 6),
            (292, 10), (318, 30),
        ),
    ),
    137: (
        52,
        (
            "ABAAAAKBBBLAAAAAAGKKKBBBdILLAAAAAAAGGGeKKKBBBfdJgIILAA"
            "AAAAAGGGGGeOKKKBBfJJhIIiLYAAAGGGGGGGjKKBbcJJJIIFAAAGGG"
            "GGGOOKbJJIIIAGGGGGOJJJIGGGGJG"
        ),
        (
            (0, 30), (72, 10), (96, 6), (108, 5), (120, 9),
            (139, 3), (144, 3), (153, 4), (161, 5), (172, 3),
            (180, 2), (187, 6), (200, 5), (213, 4), (219, 1),
            (223, 5), (233, 2), (240, 12), (266, 5), (279, 6),
            (292, 10), (318, 30),
        ),
    ),
    166: (
        63,
        (
            "ABAAAAKBBBLAAAAAAGKKKBBBdILLAAAAAAGGGeKKKBBfdJgIILAAAA"
            "AAAGGGGGeOKKBBBfJJhIIiYAAAAAAGGGGGGjkKKaBBbJJJIILFAAAA"
            "AGGGGGGGOKKQBbcJJIIIFAAAGGGGGGOOKbJJJIIIAGGGGGGOJJJIGG"
            "GGJG"
        ),
        (
            (0, 30), (72, 10), (96, 6), (108, 5), (120, 9),
            (139, 3), (144, 3), (153, 4), (161, 5), (172, 3),
            (180, 2), (187, 6), (200, 5), (213, 4), (219, 1),
            (223, 5), (233, 2), (240, 12), (266, 5), (279, 6),
            (292, 10), (318, 30),
        ),
    ),
}


class Rectangle(NamedTuple):
    x: int
    y: int
    w: int
    h: int


def _positive(*numbers):
    if any(type(z) is not int or z < 1 for z in numbers):
        raise ValueError("expected positive integers")


def _check(test):
    if not test:
        raise ArithmeticError("invalid block data")


def _one(block, symbol):
    short = [int(digit, 21) for digit in WORDS[symbol]]
    _check(len(short) == 11 and short == sorted(short))
    run = {j + p for j, p in enumerate(short)}
    cuts = BLOCKS[block][2]
    y = 0
    for r in range(31):
        long = int(r in run)
        stop = y + 12 + long
        bonus = sum(v for z, v in cuts if y <= z < stop)
        yield y, stop, long, bonus
        y = stop
    _check(y == 383)


def _advance(top, row):
    """Earliest horizontal positions, in extra units beyond the base width."""
    i = 0
    for y, z, long, c in row:
        while i < len(top) and top[i][1] <= y:
            i += 1
        j = i
        value = 0
        while j < len(top) and top[j][0] < z:
            value = max(value, top[j][2])
            j += 1
        yield y, z, value + long, long, c


def _stretch(row):
    """Keep both coefficients of the two integer endpoint coordinates."""
    total = large = 0
    for y, z, right, long, weight in row:
        start = (y, total, large)
        total += weight
        large += long * weight
        yield start, (z, total, large), right, long, weight
    _check((total, large) == (166, 63))


def _ordered(end, start):
    y, extra, hits = end
    z, more, longs = start
    return y <= z and extra <= more and (
        y // 12 < z // 12 or extra < more or hits <= longs
    )


@lru_cache(maxsize=9)
def _seed(block):
    """Verify the fixed local test for every nonnegative stretch at once."""
    d, symbols, cuts = BLOCKS[block]
    _check(len(symbols) == block and sum(v for z, v in cuts) == 166)
    _check(all(0 <= z < 383 and v > 0 for z, v in cuts))
    previous = ()
    parent = ()
    result = []
    for symbol in symbols:
        current = tuple(_advance(previous, _one(block, symbol)))
        extended = tuple(_stretch(current))
        for start, stop, right, long, _ in extended:
            _check(long <= right <= d)
            for a, b, r, _, _ in parent:
                if r > right - long:
                    _check(_ordered(b, start) or _ordered(stop, a))
        result.append(tuple((r - z, z, bonus) for y, end, r, z, bonus in current))
        previous, parent = current, extended
    return tuple(result)


def check_table():
    """Return the constant size of all locally verified packet lists."""
    rows = 0
    t0 = d0 = 1
    for t, (d, _, _) in BLOCKS.items():
        _check(t * d0 - t0 * d == 1)
        rows += sum(map(len, _seed(t)))
        t0, d0 = t, d
    _check((t0, d0) == (166, 63))
    return rows


def groups(t):
    """Yield the nonempty terms (multiplicity, block size, budget)."""
    _positive(t)
    d = (63 * t + 165) // 166
    t0 = d0 = 1
    for t1, (d1, _, _) in BLOCKS.items():
        if t * d1 <= t1 * d:
            n0 = t1 * d - t * d1
            n1 = t * d0 - t0 * d
            _check(min(n0, n1) >= 0)
            _check(n0 * t0 + n1 * t1 == t and n0 * d0 + n1 * d1 == d)
            if n0:
                yield n0, t0, d0
            if n1:
                yield n1, t1, d1
            return
        t0, d0 = t1, d1
    raise ArithmeticError("missing determinant interval")


class Plan(NamedTuple):
    transpose: bool
    v: int
    t: int
    p: int
    q: int
    a: int
    b: int

    @property
    def f(self):
        return 20 + 103 * self.v

    @property
    def s(self):
        return 11 + 63 * self.v

    @property
    def budget(self):
        return (63 * self.t + 165) // 166

    @property
    def delta(self):
        return self.p * self.a - self.q * self.b

    @property
    def base(self):
        return self.t * self.q * self.b

    @property
    def width(self):
        return self.base + self.budget * self.delta

    @property
    def height(self):
        return self.f * self.a + self.s * self.b

    @property
    def size(self):
        return self.f * self.q + self.s * self.p

    @property
    def count(self):
        return self.size * self.t

    def _position(self, index):
        lane, local = divmod(index, self.size)
        budget = 0
        unit = self.q * self.b
        offset = lane * unit
        for copies, block, d in groups(self.t):
            if lane >= copies * block:
                lane -= copies * block
                budget += copies * d
                continue
            copy, i = divmod(lane, block)
            offset += (budget + copy * d) * self.delta
            y = 0
            for left, long, c in _seed(max(2, block))[i]:
                w, h, n = (self.a, self.b, self.p) if long else (self.b, self.a, self.q)
                m = 1 + self.v * c
                if local < m * n:
                    r, col = divmod(local, n)
                    x = offset + left * self.delta + col * w
                    return Rectangle(x, y + r * h, w, h)
                local -= m * n
                y += m * h
            break
        raise ArithmeticError("invalid tile address")


def verify(A, B, a, b, n, P):
    """Test a positive witness. The price conditions are unnecessary."""
    _positive(A, B, a, b, n)
    if type(P) is not Plan or len(P) != 7 or type(P.transpose) is not bool:
        return False
    W, H = (B, A) if P.transpose else (A, B)
    if any(type(v) is not int or not 0 <= v <= max(W, H) for v in P[1:5]):
        return False
    if min(P.t, P.p, P.q) < 1:
        return False
    if type(P.a) is not int or type(P.b) is not int:
        return False
    if (P.a, P.b) != tuple(sorted((a, b))) or not 0 < P.s * (P.b - P.a) < P.a:
        return False
    if P.delta <= 0 or P.height > H or P.width > W or P.count < n:
        return False
    for _, block, _ in groups(P.t):
        _seed(max(2, block))
    return True


def write(A, B, a, b, n, plan):
    if not verify(A, B, a, b, n, plan):
        raise ValueError("not a certified fit")
    size = max(A, B).bit_length()
    return str(int(plan.transpose)) + "".join(f"{z:0{size}b}" for z in plan[1:5])


def read(A, B, a, b, n, code):
    _positive(A, B, a, b, n)
    size = max(A, B).bit_length()
    if type(code) is not str or len(code) != 1 + 4 * size or set(code) - {"0", "1"}:
        return None
    fields = [int(code[i:i+size], 2) for i in range(1, len(code), size)]
    P = Plan(code[0] == "1", *fields, *sorted((a, b)))
    return P if verify(A, B, a, b, n, P) else None


def lookup(A, B, a, b, n, code, index):
    """Return the original-axis rectangle at a zero-based index below n."""
    P = read(A, B, a, b, n, code)
    if P is None:
        raise ValueError("invalid certificate")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("tile index outside prefix")
    x, y, w, z = P._position(index)
    return Rectangle(y, x, z, w) if P.transpose else Rectangle(x, y, w, z)


def thresholds(A, B, a, b, n):
    """Recognize priced descriptors by count or by width, on either axis."""
    _positive(A, B, a, b, n)
    a, b = sorted((a, b))
    if a == b:
        return
    u = b - a
    for W, H, flip in ((A, B, False), (B, A, True)):
        m, r = divmod(H, a)
        s = r // u
        f = m - s
        v, rem = divmod(s - 11, 63)
        if v < 0 or rem or f != 20 + 103 * v or (f - 1) * u >= a:
            continue
        effective = f * a + s * b
        pairs = []
        x = n * a // effective
        y, r = divmod(n - f * x, s)
        if not r:
            pairs.append((x, y))
        x = W // b
        for j in (1, 2, 3):
            pairs.append((x, x * b // a + j))
        for x, y in dict.fromkeys(pairs):
            if not 0 < x < y or not (f - 1) * y < f * x:
                continue
            t = gcd(x, y)
            P = Plan(flip, v, t, y // t, x // t, a, b)
            if P.delta <= 0:
                continue
            excess = (b + pow(P.q, -1, P.p) * P.delta) // P.p
            if P.budget * P.delta <= excess:
                yield P, P.base + excess


def decide(A, B, a, b, n):
    """Return (True, bit string), (False, None), or None if inconclusive."""
    raw = A, B, a, b, n
    for plan, limit in thresholds(*raw):
        W = B if plan.transpose else A
        if n <= plan.count and W >= plan.width:
            return True, write(*raw, plan)
        if (n >= plan.count and W < plan.width) or (n > plan.count and W < limit):
            return False, None
    return None


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description="Check a pallet and locate a tile.")
    for field in ("A", "B", "a", "b", "n"):
        parser.add_argument(field, type=int)
    parser.add_argument("--tile", type=int)
    args = parser.parse_args()
    raw = args.A, args.B, args.a, args.b, args.n
    ans = decide(*raw)
    if ans is None:
        print("Inconclusive")
    elif not ans[0]:
        print("No")
    else:
        print("Yes", ans[1])
        if args.tile is not None:
            print(lookup(*raw, ans[1], args.tile))
