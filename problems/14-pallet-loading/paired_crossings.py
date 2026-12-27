"""Two simultaneous backward changes when b = da+1.

The packet names C,A,M,B,R are in horizontal order. Individual column
indices within R run from the right, within the other packets from the
left. Each row list has bounded length, independent of all parameters.
"""
from cyclic import Grid


def applies(a, d, s, t):
    """The cases requiring the two-block construction after earlier tests."""
    m, e = divmod(s*t, a)
    u = a-t
    h, odd = divmod(u, 2)
    k = (s-m)//2
    if not (0 < s <= a-2 and 0 < t <= a-2 and e == 1 and m >= u
            and u >= 5 and d >= 2*u-1+odd and k >= 2):
        return False
    if not odd:
        return ((h-1)*(d*(m+1)+1) < d*k*t and 2*k >= h)
    if (s-m) % 2:
        return False
    return h >= 4 or k == h and (t+1)//u >= (8 if h == 2 else 6)


def late(n):
    return "L", n, 0, 0


def early(n):
    return "E", n, 0, 0


class Pair:
    """The two backward packets and the three groups that supply them.

    At each move the lists are read from left to right. With odd u,
    stage 0 precedes move 0. With even u, the first marker is move 0.
    L and R count reserved late positions. F and G include the early
    positions as well. Methods take a pair index unless named j (a
    stage index) or i in mark, word and locate (a marker index).
    """
    def __init__(self, a, d, s, t):
        if not applies(a, d, s, t):
            raise ValueError("outside two-block hypotheses")
        self.a, self.d, self.s, self.t = a, d, s, t
        self.b = b = d*a+1
        m = s*t//a
        self.u = u = a-t
        self.h, self.odd = h, odd = divmod(u, 2)
        self.k = k = (s-m)//2
        self.alpha = alpha = (k+1-odd)//2
        self.gamma = gamma = k-alpha
        self.extra = d-2*u+1-odd
        self.before = 1 if odd else a-1
        self.last = (u-1+odd)*(a-1)
        self.height = (u*a+t)*b-(1-odd)*(b-1)
        self.count = (self.height*(a+s)-1)//a

        if odd:
            P, r = divmod(alpha*t, h)
            Z = r+1+(P-r-1) % k
            if Z > min(h, P):
                P += 1
                Z = P % k
        else:
            P = (alpha*t+h-1)//h
        Q = m+1-odd-P
        self.widths = {"C": alpha, "A": P, "M": k, "B": Q, "R": gamma}
        self.p, self.q = p, q = d*P+1, d*Q+1
        self.spare = b-p-q
        if not odd:
            # The outer groups have no late positions in reserve initially.
            self.left = h*p-d*alpha*t
            self.right = (h-1)*q-d*gamma*t
            self.phi = self.rad = self.adjust = self.middle_credit = 0
            return

        # The first two shifts transfer a nonmultiple of d between sides.
        I, J = alpha*t-h*P, gamma*t-(h+1)*Q
        X = Z-I
        c_units = 2 if h == 2 else max(1, X-2, X-1-J)
        self.c = d*c_units-1
        self.z = d-1
        self.phi = max(self.z, d*I-h)
        self.ell = self.phi+self.z
        self.rad = self.spare-3*self.z-self.c-self.phi
        self.coin = int(X == 1 and h > 2)
        self.x = d*(X+self.coin)-(u+1)
        self.y = 2*self.z+self.c-self.x
        self.left = self.phi-d*I+h
        self.right = self.rad+self.z-d*J+h+1
        self.middle_credit = p+2*self.z+self.c
        self.Z = Z

    def mark(self, i):
        return (i+1)*self.b-1 if self.odd else (self.a-1+i)*self.b

    def final_mid(self):
        return self.spare-self.left-self.right-self.extra

    def L(self, i):
        if i == 0:
            return self.phi
        return max((self.phi+i*self.p) % self.d, self.left-(self.h-i)*self.p)

    def R(self, i):
        if i == 0:
            return self.rad
        return max((self.rad+i*self.q) % self.d,
                   self.right-(self.h-1+self.odd-i)*self.q)

    def F(self, i):
        if not self.odd:
            return self.left+self.extra+self.h-1-i
        if i == self.h:
            return self.left+self.extra
        return self.ell+self.x+1-i-(i > 1)*self.coin*self.d

    def middle_odd(self, i):
        if i == self.h:
            return self.final_mid()-(self.d*self.Z+1 if self.odd else 0)
        return ((i-1)*(self.p+self.q)+self.q+self.middle_credit) % (self.k*self.d)

    def G(self, i):
        if i == self.odd:
            return self.spare-self.F(i)
        return self.spare-self.F(i-1)-self.middle_odd(i)

    def middle_even(self, i):
        if self.odd and i == self.h:
            return self.final_mid()
        return self.spare-self.F(i)-self.G(i)

    def left_steps(self, i):
        return (self.phi+i*self.p-self.L(i))//self.d

    def right_steps(self, i):
        return (self.rad+i*self.q-self.R(i))//self.d + self.odd*(self.widths["B"]+1)

    def mid_steps(self, j):
        if self.odd and j < 2:
            return (self.p+self.z+j*(self.q+self.c))//self.d
        i, parity = divmod(j, 2)
        rem = self.middle_odd(i+1) if parity else self.middle_even(i)
        return (i*(self.p+self.q)+parity*self.q+self.middle_credit-rem)//self.d

    def word(self, i):
        """Return the list just above marker i. For i<0 use the initial list."""
        L, E = late, early
        d, a, t = self.d, self.a, self.t
        p, q = self.p, self.q
        widths = self.widths

        def whole(tag, phase):
            return tag, widths[tag], 0, phase

        C, M, R = whole("C", 0), whole("M", 0), whole("R", 0)
        A, B = whole("A", 0), whole("B", 0)
        if i < 0:
            if self.odd:
                return [L(self.ell), C, A, L(p+self.z), M, L(self.c),
                        B, R, L(q+self.z+self.rad)]
            return [C, A, E(p+self.F(0)), M, B, E(q+self.G(0)), R]
        if i >= self.last:
            C, M, R = whole("C", t), whole("M", t), whole("R", t)
            A, B = whole("A", -self.u), whole("B", -self.u)
            if self.odd:
                return [L(self.left), C, L(p+self.extra), A, M,
                        L(q+self.final_mid()), B, R, L(self.right)]
            return [L(self.left), C, A, L(p+self.extra+self.final_mid()),
                    M, B, L(q), R, L(self.right)]
        j, off = divmod(i, a-1)
        j += 1-self.odd
        A, B = whole("A", -j), whole("B", -j)
        phase = off-j

        def packet(tag, done, between=()):
            width = widths[tag]
            v, cut = divmod(done, width)
            if not cut:
                return [whole(tag, v)]
            return [(tag, cut, 0, v+1), *between, (tag, width-cut, cut, v)]

        def advance(tag, old, goal, saved, stock, reserve, divide=False):
            """Consume a late run to the left, reflected for R."""
            width = widths[tag]
            if phase+1 < old//width:
                return [L(saved), *packet(tag, old), L(stock), E(reserve)]
            if phase+1 == old//width and stock:
                cut = old % width
                if cut:
                    pos = packet(tag, old, [L(stock)])
                else:
                    pos = [L(stock), *packet(tag, old)]
                return [L(saved), *pos, E(reserve)]
            now = max(old, min(goal, (phase+1)*width))
            used = (now-old)*d
            if divide and now == goal and goal % width:
                return [*packet(tag, goal, [E(self.x-self.z)]), E(q+self.y)]
            return [L(saved+stock-used), *packet(tag, now), E(reserve+used)]

        def deliver(old, goal, e, rem, special=False):
            # M advances left, then crosses the early run at the next red marker.
            w = self.k
            need = d*(goal-old)
            if phase < old//w:
                if special and old % w:
                    return [L(need), *packet("M", old, [E(e)])]
                if phase+1 < old//w:
                    return [L(need+rem), E(e), *packet("M", old)]
                return [L(need), E(e), *packet("M", old), L(rem)]
            now = min(goal, (phase+1)*w)
            used = (now-old)*d
            if now == goal:
                if phase >= (goal+w-1)//w:
                    return [E(e+used), *packet("M", goal), L(rem)]
                if goal % w:
                    return [*packet("M", goal, [E(e+used)]), L(rem)]
            return [L(need-used), *packet("M", now), E(e+used), L(rem)]

        if self.odd and j == 0:
            mid = deliver(0, self.mid_steps(0), 0, self.c)
            end = advance("R", 0, self.right_steps(0), self.rad+q+self.z, 0, 0)
            return [L(self.ell), C, A, *mid, B, *end[::-1]]
        if self.odd and j == 1:
            before, goal = self.mid_steps(0), self.mid_steps(1)
            left = advance("C", 0, self.left_steps(1), self.phi+p, 0, 0)
            if phase >= (goal+self.k-1)//self.k:
                if goal % self.k:
                    mid = [*packet("M", goal, [E(self.x)]), E(q+self.y)]
                else:
                    mid = [E(self.x), *packet("M", goal), E(q+self.y)]
            else:
                mid = [E(self.z), *advance("M", before, goal, 0, q+self.c, self.z, True)]
            return [*left, L(self.z), A, *mid, B, *packet("R", self.right_steps(0))[::-1], L(self.rad)]

        n = (j+1)//2
        if j % 2:
            f, g = self.F(n-1), self.G(n-1)
            left = advance("C", self.left_steps(n-1), self.left_steps(n),
                           self.L(n-1), p, f-self.L(n-1))
            mid = advance("M", self.mid_steps(j-1), self.mid_steps(j),
                          0, q+self.middle_even(n-1), g-self.R(n-1))
            end = packet("R", self.right_steps(n-1))[::-1]
            return [*left, A, *mid, B, *end, L(self.R(n-1))]

        start = [L(self.L(n)), *packet("C", self.left_steps(n)), A]
        if self.odd and j == 2:
            start += [E(self.phi-self.L(n))]
            mid = deliver(self.mid_steps(1), self.mid_steps(2), self.x, 0, True)
            supply = self.y
        else:
            start += [E(self.F(n-1)-self.L(n))]
            mid = deliver(self.mid_steps(j-1), self.mid_steps(j), 0, self.middle_even(n))
            supply = self.G(n)-self.R(n-1)
        end = advance("R", self.right_steps(n-1), self.right_steps(n),
                      self.R(n-1), q, supply)
        return [*start, *mid, B, *end[::-1]]

    def locate(self, i, tag, rank):
        x = 0
        for name, size, first, phase in self.word(i):
            if name == tag and first <= rank < first+size:
                j = rank-first
                if name == "R":
                    j = size-1-j
                return x+j*self.b, phase
            x += size*(self.a if name in ("E", "L") else self.b)
        raise ArithmeticError("missing column")

    def read(self, index):
        """One tile, without generating the other rows, columns or events."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        a, b = self.a, self.b
        total = (self.before+self.last+a-1)*b
        if index < total:
            layer, r = divmod(index, b)
            i = layer-self.before
            x = 0
            for name, size, _, _ in self.word(i):
                if name in ("E", "L"):
                    if r < size:
                        return Grid(x+r*a, self.mark(i)+int(name == "L"), a, b, 1, 1)
                    r -= size
                    x += size*a
                else:
                    x += size*b
            raise ArithmeticError("missing vertical tile")
        index -= total
        for name, width in self.widths.items():
            terminal = -self.u if name in ("A", "B") else self.t
            rows = (self.height-terminal)//a
            if index >= width*rows:
                index -= width*rows
                continue
            line, rank = divmod(index, width)
            lo, hi = -1, self.last+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                _, shift = self.locate(mid-1, name, rank)
                if (self.mark(mid)-1-shift)//a+1 <= line:
                    lo = mid
                else:
                    hi = mid
            x, phase = self.locate(lo, name, rank)
            return Grid(x, line*a+phase, b, a, 1, 1)
        raise ArithmeticError("missing horizontal tile")
