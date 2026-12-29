"""Constructive equal-area cuts with bounded numbers of pending factors.

The owner only needs right() and top() methods. The program uses paired._List
from 14-pallet-loading, which also tracks the two projections' group words.
"""
from pumping import MATCHES, balance, dyadic


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def area(piece):
    return piece.w * piece.h if piece is not None else 0


class Rows:
    """Visit the upper-right corner first. The reading axis may be exchanged."""
    def __init__(self, owner, piece, turn=False):
        self.owner = owner
        self.side = owner.top if turn else owner.right
        self.down = owner.right if turn else owner.top
        self.width = piece.h if turn else piece.w
        self.size = area(piece)
        self.body = piece
        self.end = None
        self.left = self.width

    def take(self, n):
        require(0 < n <= self.size, "bad area request")
        self.size -= n
        if self.end is None and n % self.width == 0:
            self.body, box = self.down(self.body, n // self.width)
        else:
            require(n <= self.left, "not a single rectangle")
            if self.end is None:
                self.body, self.end = self.down(self.body, 1)
            self.end, box = self.side(self.end, n)
            self.left = self.width if self.end is None else self.left - n
        return box

    def pieces(self, n):
        require(0 <= n <= self.size, "invalid overlap")
        if self.end is not None and n:
            k = min(n, self.left)
            yield self.take(k)
            n -= k
        q, r = divmod(n, self.width)
        if q:
            yield self.take(q * self.width)
        if r:
            yield self.take(r)


def _overlap(first, second):
    """One interval between consecutive packet boundaries."""
    if first.width > second.width:
        return [(v, u) for u, v in _overlap(second, first)]
    w, W = first.width, second.width
    require(W % w == 0, "reading widths are not nested")
    pairs = []
    n = min(first.size, second.size)

    def end_piece(size):
        for rect in first.pieces(size):
            pairs.append((rect, second.take(area(rect))))

    if second.left < W:
        k = min(second.left, n)
        end_piece(k)
        n -= k
    rows, last = divmod(n, W)
    if rows and first.left == w:
        pairs.append((first.take(rows * W), second.take(rows * W)))
    elif rows:
        z = first.left
        pairs.append((first.take(z), second.take(z)))
        if W > w:
            pairs.append((first.take(W - w), second.take(W - w)))
        rest = first.take((rows - 1) * W) if rows > 1 else None
        pairs.append((first.take(w - z), second.take(w - z)))
        if rest is not None:
            pairs.append((rest, second.take(area(rest))))
    end_piece(last)
    require(1 <= len(pairs) <= 10, "overlap cost")
    return pairs


class Receiver:
    """One large dyadic strip and the other pieces of its own collection."""
    def __init__(self, owner, pieces):
        require(1 <= len(pieces) <= 3, "expected at most three rectangles")
        self.owner = owner
        self.packets = []
        self.tails = []
        largest = max(pieces, key=area)
        self.cross = largest.h > largest.w
        self.reserve = None
        self.side = owner.top if self.cross else owner.right
        self.down = owner.right if self.cross else owner.top
        for p in pieces:
            use = p is largest
            turn = use and self.cross
            cut = owner.top if turn else owner.right
            for _ in range(8):
                if p is None:
                    break
                w = dyadic(p.h if turn else p.w)
                p, strip = cut(p, w)
                if use:
                    self.reserve = strip
                    self.B = w
                    self.h = strip.w if turn else strip.h
                    use = False
                else:
                    self.packets.append((strip, turn))
            if p is not None:
                self.tails.append(p)
        require(len(self.packets) <= 23, "ordinary packet count")

    def receive(self, source):
        """Issue one to four pairs per opposite remainder."""
        if self.h < 12:
            if source.tails:
                self.reserve, row = self.down(self.reserve, 1)
                for p in source.tails:
                    row, used = self.side(row, area(p))
                    yield p, used
                if row is not None:
                    self.packets.append((row, not self.cross))
        else:
            H = dyadic(self.h // 12)
            require(self.B >= 4 * H, "reserve ratio")
            for p in source.tails:
                for part, height in split_corner(source.owner, p, self.B, H):
                    self.reserve, row = self.down(self.reserve, height)
                    row, used = self.side(row, area(part) // height)
                    yield part, used
                    if row is not None:
                        self.packets.append((row, not self.cross))
        if self.reserve is not None:
            self.packets.append((self.reserve, self.cross))
        require(len(self.packets) <= 36, "packet count")

    def readers(self):
        for p, turn in self.packets:
            reader = Rows(self.owner, p, turn)
            require(dyadic(reader.width) == reader.width, "dyadic width")
            yield reader


def split_corner(owner, p, B, H):
    """At most four pairs. Return each source piece and its receiving height."""
    require(0 < area(p) <= B * H and B >= 4 * H, "small rectangle dimensions")
    t = balance(B, H, p.w)
    u = H // t
    require(t * u == H, "invalid balance")
    wide, thin = owner.right(p, p.w % t)
    for piece, row_height, last_height in ((wide, H, t), (thin, u, 1)):
        if piece is None:
            continue
        body, end = owner.top(piece, p.h % u)
        for part, height in ((body, row_height), (end, last_height)):
            if part is None:
                continue
            require(area(part) % height == 0 and area(part) <= B * height, "strip capacity")
            yield part, height


def match(first, second, left, right):
    """Yield equal-area piece pairs. Call pop on each owner as pairs are used."""
    require(sum(map(area, left)) == sum(map(area, right)) > 0, "different totals")
    A, B = Receiver(first, left), Receiver(second, right)
    sent = 0
    for p, q in B.receive(A):
        yield p, q
        sent += 1
    for q, p in A.receive(B):
        yield p, q
        sent += 1
    require(sent <= 24, "remainder cost")
    ai, bi = A.readers(), B.readers()
    a, b = next(ai, None), next(bi, None)
    while a is not None and b is not None:
        for p, q in _overlap(a, b):
            yield p, q
            sent += 1
        if not a.size:
            a = next(ai, None)
        if not b.size:
            b = next(bi, None)
    require(a is None and b is None and 1 <= sent <= MATCHES, "matching cost")


def interval(a, b, n):
    """A general packet overlap, with arbitrary integral reading widths."""
    if a.width % b.width == 0 or b.width % a.width == 0:
        require(n == min(a.size, b.size), "overlap must end at a packet end")
        yield from _overlap(a, b)
    else:
        left, right = list(a.pieces(n)), list(b.pieces(n))
        yield from match(a.owner, b.owner, left, right)
