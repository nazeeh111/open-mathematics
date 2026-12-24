"""Exact short lists of converted bands in binary pallet loading.

The integer tests use residue counts, the two-variable strip solver and
a Euclidean algorithm for convex hulls. A failed search beyond the proved
range need not be an exclusion. See the projection and matching proof.
"""
from dataclasses import dataclass, fields, replace
from fractions import Fraction
from math import gcd

from integer_strip import maximize
from thin import floor_sum


def _hull(n, p, q, m):
    """Abscissas including all vertices of (x, floor((p*x+q)/m)), 0<=x<=n."""
    for upper in (True, False):
        N, P, Q, M = n, p, q, m
        frames = []
        while True:
            P, Q = P % M, Q % M
            if 2*P > M:
                P, Q, upper = M-P, M-1-Q, not upper
            height = (P*N+Q)//M
            if not height:
                xs = {0, N}
                break
            frames.append((N, P, Q, M, upper))
            N, P, Q, M, upper = height-1, M, M-Q+P-1, P, not upper
        for N, P, Q, M, upper in reversed(frames):
            xs = {0, N} | {((x+1)*M-Q+P-1)//P - (not upper) for x in xs}
        yield from sorted(xs)


def _restricted_hull(a, b, r, lo, hi, last):
    """Extremal repetition counts t with lo <= (r-t*b) mod a <= hi."""
    # t is itself a residue as a function of R=(r-t*b) mod a.
    inv = pow(b, -1, a)

    def first(x, step):
        def count(n):
            return (floor_sum(n, a, -step*inv, (r-x)*inv)
                    - floor_sum(n, a, -step*inv, (r-x)*inv-last-1))
        left, right = 0, hi-lo+1
        if not count(right):
            return None
        while left+1 < right:
            mid = (left+right)//2
            if count(mid):
                right = mid
            else:
                left = mid
        return x+step*left

    start = first(lo, 1)
    if start is None:
        return
    stop = first(hi, -1)
    for i in _hull(stop-start, -inv, (r-start)*inv, a):
        t = (r-start-i)*inv % a
        if t <= last:
            yield t


def _ranges(a, b, B, z, w, offset):
    """Intervals of R with one affine formula for the marginal cost."""
    least, most = max(0, z+w-B), min(z, w)
    changes = sorted({0, a, b % a, 2*b % a, (b+(a+1)//2) % a})
    for lo, end in zip(changes, changes[1:]):
        r0, r1, r2 = [(lo-i*b) % a for i in range(3)]
        # Each entry gives residue at lo, slope, multiplicity. Replace
        # every freely switchable pair by two fixed or one pooled entry.
        runs = [(r0, 1, B-z-w+least), (r1, 1, z+w-2*most), (r2, 1, least)]
        if r0+r2 == 2*r1:
            runs += [(r0, 1, most-least), (r2, 1, most-least)]
        else:
            runs += [(2*r1 % a, 2, most-least)]
        constant = offset+sum((v-s*lo)*n for v, s, n in runs)
        cuts = {lo, end}
        used = 0
        for _, _, n in sorted(runs, reverse=True)+[(0, 0, 0)]:
            cut = (a*used-constant)//B+1
            if lo < cut < end:
                cuts.add(cut)
            used += n
        edges = sorted(cuts)
        for x, y in zip(edges, edges[1:]):
            yield x, y-1


def _progression(a, b, n, lower, upper):
    """Sizes 1..n with residue in [lower,upper], under the short-interval lemma."""
    if upper < lower:
        return None

    def count(m):
        return (floor_sum(m, a, b, b-lower)
                - floor_sum(m, a, b, b-upper-1))

    def select(j):
        lo, hi = 0, n
        while lo+1 < hi:
            mid = (lo+hi)//2
            if count(mid) >= j:
                hi = mid
            else:
                lo = mid
        return hi

    m = count(n)
    if not m:
        return None
    z = select(1)
    p = select(2)-z if m > 1 else 0
    return z, p, m-1


def _minimum(a, b, n):
    """Minimum positive residue of z*b mod a for 1<=z<=n<a."""
    return min((x+1)*b % a for x in _hull(n-1, b, b, a))


def _point(xmax, ymax, inequalities):
    """Find a point of a box satisfying a list of affine inequalities >= 0."""
    if xmax < 0 or ymax < 0:
        return None
    # Interpolate each affine function at the origin and the unit vectors.
    c = inequalities(0, 0)
    p = [(i-k, j-k, k, 1)
         for i, j, k in zip(inequalities(1, 0), inequalities(0, 1), c)]
    # Pad the bound on x so that maximize's extra diagonal is redundant.
    p.append((-1, 0, xmax, 1))
    try:
        _, x, y = maximize(p, 0, xmax+ymax, ymax, 1, 0)
    except ValueError:
        return None
    return x, y


def _record(record, cls):
    """Require all and only the declared fields with their exact scalar types."""
    if type(record) is not cls:
        return False
    data = vars(record)
    return (type(data) is dict and data.keys() == {f.name for f in fields(cls)}
            and all(type(data[f.name]) is f.type for f in fields(cls)))


@dataclass(frozen=True)
class Packets:
    left: int = 0       # group at the left edge
    right: int = 0      # group at the right edge
    shared: int = 0     # common bands in those two groups
    whole: int = 0      # convert all bands this many times before the left group
    copies: int = 1     # consecutive copies of the left group

    def valid(self, beta):
        if not _record(self, Packets):
            return False
        return (self.whole >= 0 and 0 <= self.left < beta and 0 <= self.right < beta
                and max(0, self.left+self.right-beta) <= self.shared <= min(self.left, self.right)
                and (self.copies == 1 or self.copies == 2
                     and self.left == self.right > 0 and not self.whole))

    def cost(self, a, b, beta):
        return (self.copies*(self.left*b % a) + self.right*b % a
                + self.whole*(beta*b % a))

    def portions(self, beta):
        """Half-open index ranges with constant left and right multiplicity."""
        u = self.left-self.shared
        v = u+self.right
        return [(i, j, self.copies*l+self.whole, r) for i, j, l, r in
                ((0, u, 1, 0), (u, self.left, 1, 1),
                 (self.left, v, 0, 1), (v, beta, 0, 0)) if i < j]


@dataclass(frozen=True)
class Demand:
    a: int
    b: int
    beta: int
    k: int
    r: int
    delta: int          # D for the plus sign, -2D for the minus sign
    e: int

    def cap(self, mu):
        return self.k*(max(0, self.delta)+self.e-mu)

    def basic(self):
        c = (self.beta*self.r+self.delta-self.e)//self.a
        return (self.a-self.r)*c <= self.cap(0)

    def accepts(self, packets):
        """Check sizes, repetitions, overlap, price, residues and signed supply."""
        if type(packets) is not Packets or not Packets.valid(packets, self.beta):
            return False
        if (self.beta*self.r+self.delta-self.e) % self.a:
            return False
        mu = packets.cost(self.a, self.b, self.beta)
        if mu > self.e:
            return False
        runs = [(j-i, (self.r-(u+v)*self.b) % self.a)
                for i, j, u, v in packets.portions(self.beta)]
        return min(self._slacks(runs, mu)) >= 0

    def _slacks(self, runs, mu):
        # Multiplicities and mu may be affine forms evaluated off the box.
        # Include zero runs when interpolating. All residues stay fixed.
        a = self.a
        ac = sum(n*r for n, r in runs)+self.delta-self.e+mu
        return [a*self.cap(mu)-(a-v)*ac+a*sum(n*max(r-v, 0) for n, r in runs)
                for v in [0, a]+[r for _, r in runs]]

    def _pair(self, z, w, h, mu):
        r = [(self.r-i*self.b) % self.a for i in range(3)]
        n = (self.beta-z-w+h, z+w-2*h, h)
        return [h, z-h, w-h, n[0], self.e-mu]+self._slacks(list(zip(n, r)), mu)

    def _one(self, budget):
        # x is the size and y is floor(b*x/a) after reducing b modulo a.
        a, b, B = self.a, self.b % self.a, self.beta

        def test(x, y):
            nu = x*b-a*y
            return [x-1, nu-1, budget-nu]+self._pair(x, 0, 0, nu)

        t = _point(B-1, B, test)
        if t is not None:
            return Packets(left=t[0])

    def _two(self, proper, budget):
        a, b, B = self.a, self.b, self.beta
        if budget == 3*proper:
            z = proper*pow(b, -1, a) % a
            w = (2*z) % a
            if 0 < w < B:
                t = _point(0, B, lambda _, h: self._pair(z, w, h, budget))
                if t is not None:
                    return Packets(z, w, t[1])
        seq = _progression(a, b, B-1, proper, min(budget-proper, 2*proper-1))
        if seq is None:
            return None
        z0, p, m = seq
        nu, drop = z0*b % a, -p*b % a
        for odd in (0, 1):
            def test(x, h):
                z = z0+p*x
                cost = 2*nu-(2*x+odd)*drop
                return [budget-cost]+self._pair(z, z+p*odd, h, cost)

            t = _point(m-odd, B, test)
            if t is not None:
                x, h = t
                z = z0+p*x
                return Packets(z, z+p*odd, h)

    def _after(self, t):
        return replace(self, r=(self.r-t*self.b) % self.a,
                       e=self.e-t*(self.beta*self.b % self.a))

    def _fixed(self, z, w, budget):
        a, b, B = self.a, self.b, self.beta
        cost = z*b % a+w*b % a
        if cost > budget:
            return None
        last = (budget-cost)//(B*b % a)
        for lo, hi in _ranges(a, b, B, z, w, self.delta-self.e+cost):
            for t in _restricted_hull(a, b, self.r, lo, hi, last):
                after = self._after(t)
                v = _point(0, B, lambda _, h: after._pair(z, w, h, cost))
                if v is not None:
                    return Packets(z, w, v[1], t)

    def _short(self, proper, budget):
        a, b, B = self.a, self.b, self.beta
        f, price = divmod(B*b, a)
        if proper <= 2*price:
            # At most six full packets. The two proper sizes may vary.
            for t in range(budget//price+1):
                after = self._after(t)
                left = budget-t*price
                p = after._one(left) or after._two(proper, left)
                if p is not None:
                    return replace(p, whole=t)
        else:
            # At most five proper sizes. The full count may be exponential.
            inv = pow(f, -1, B)
            sizes = sorted({j*inv % B for j in range(6)})
            for z in sizes:
                for w in sizes:
                    if z and w <= z:
                        p = self._fixed(z, w, budget)
                        if p is not None:
                            return p

    def _twice(self, proper):
        # Two successive copies of one proper packet on the left and
        # a third copy on the right. h counts the triply used bands.
        a, b, B = self.a, self.b, self.beta
        z = proper*pow(b, -1, a) % a
        rs = [(self.r-j*b) % a for j in range(4)]

        def test(_, h):
            mult = [B-2*z+h, z-h, z-h, h]
            return mult+self._slacks(list(zip(mult, rs)), 3*proper)

        answer = _point(0, z, test)
        if answer is not None:
            return Packets(z, z, answer[1], 0, 2)

    def _triple(self, proper):
        """Necessary at e=3*proper after all tested constructions fail."""
        a, b, B = self.a, self.b, self.beta
        z = proper*pow(b, -1, a) % a
        rs = [(self.r-j*b) % a for j in range(4)]
        D = self.delta if self.delta >= 0 else -self.delta//2
        P = self.cap(self.e)
        Q = P-self.delta
        gap = min(b % a, -b % a)
        if D+P+Q < gap:
            return False
        # In a negative row, every matched path goes only to the right.
        # A common middle group has starts within D of one another.
        signed = self.delta < 0 and 2*D < a

        def test(n2, n3):
            n1 = 3*z-2*n2-3*n3
            n0 = B-n1-n2-n3
            return [n0, n1]+self._slacks(list(zip((n0, n1, n2, n3), rs)), self.e)

        if not signed or D+rs[2] >= gap:
            high = _point(B, B, lambda x, y: [x+y-z-1]+test(x, y))
            if high is not None:
                return True
        if not signed or D+max(rs[1], rs[3]) >= gap:
            low = _point(B, B, lambda x, y: [z-x-y-1, y-1]+test(x, y))
            if low is not None:
                return True
        return False

    def _repeats(self):
        price = self.beta*self.b % self.a
        for t in _hull(self.e//price, -self.b, self.r, self.a):
            p = Packets(whole=t)
            if self.accepts(p):
                return p

    def search(self):
        """On the difficult row return (construction, conclusive)."""
        if self.basic():
            return Packets(), True
        proper = _minimum(self.a, self.b, self.beta-1)
        smallest = min(proper, self.beta*self.b % self.a)
        threshold = 3*proper
        if self.e >= smallest:
            p = self._repeats() or self._short(proper, min(self.e, threshold))
            if p is None and self.e >= threshold:
                p = self._twice(proper)
            if p is not None:
                if not self.accepts(p):
                    raise ArithmeticError("inconsistent packet calculation")
                return p, True
        exact = (self.e < threshold or self.e == threshold
                 and (not self.delta or not self._triple(proper)))
        return None, exact or self._excluded(smallest, threshold) or self.separated_arcs()

    def separated_arcs(self):
        """Test both ways of counting the auxiliary intervals modulo a.

        This is an exclusion test. It starts from the column projection
        and does not require enough width for the constructive schedules.
        Input follows the exceptional-row hypotheses of the paper.
        """
        a, b, B, k, r, e = self.a, self.b, self.beta, self.k, self.r, self.e
        lam = b % a
        if not (0 < e < min(lam, a-lam) and 0 < r < a):
            return False
        price = _minimum(a, lam, B)
        if price > e:
            return not self.basic()
        z = price*pow(lam, -1, a) % a
        # Is there an affordable size off the line through (z,price)?
        # Check both signs without assuming that price/size is minimized.
        # z*u and price*x agree modulo a. If both lie in (0,a)
        # then every affordable pair already has the right slope.
        if max(z*e, price*B) >= a:
            for sign in (-1, 1):
                def outside(x, y):
                    u = lam*x-a*y
                    return [x-1, u-1, e-u, sign*(z*u-price*x)-1]
                if _point(B, B, outside) is not None:
                    return False

        D = self.delta if self.delta >= 0 else -self.delta//2
        c = (B*r+self.delta-e)//a
        lo, hi = 0, e//price
        cuts = []
        for length, width, count, J, fee, factor in [
            (lam, r, c, (z*lam-price)//a, k*max(0, self.delta), k),
            (a-lam, a-r, B-c, (z*(a-lam)+price)//a,
             k*max(0, self.delta)-self.delta, k+1)
        ]:
            # (a-width)*(count-J*p) <= fee + factor*(e-p*price)
            coeff = (a-width)*J-factor*price
            rhs = (a-width)*count-fee-factor*e
            if coeff > 0:
                lo = max(lo, -(-rhs//coeff))
            elif coeff < 0:
                hi = min(hi, rhs//coeff)
            elif rhs > 0:
                return True
            h, u = divmod(width, length)
            if h:
                cuts.append((length, h, u, count, J, fee, factor, a-width))
        if lo > hi:
            return True
        for length, h, u, count, J, fee, factor, tail in cuts:
            if D+e-lo*price+u >= length:
                continue
            s = h-1+min(tail, (tail-1+length-1)//length+1)
            first = -(-lo//h)*h
            last = hi//h*h
            def slack(p):
                return (z*(p//h)+(h-1)*B+s*(J*p-count)
                        +fee+factor*(e-p*price)-p*z)
            if max(slack(p) for p in (lo, hi, first, last) if lo <= p <= hi) < 0:
                return True
        return False

    def _excluded(self, smallest, threshold):
        """Two necessary conditions from signed distances on the matched chains."""
        a, b, B = self.a, self.b, self.beta
        unit, z = min((Fraction(j*b % a, j), j)
                      for j in _hull(B, b, 0, a) if j)
        # Recover the primitive lattice vector on the minimizing ray.
        z //= gcd(z, z*b//a)
        D = self.delta if self.delta >= 0 else -self.delta//2
        width = D+2*(self.e-threshold)+2*self.cap(threshold)-self.delta
        if z*self.e < a and z*width+threshold < a:
            return True
        slopes = [(i, (self.r-i*b) % a)
                  for i in set(_hull(self.e//smallest, -b, self.r, a))]
        # If for some v in [0,a] every line is strictly positive,
        # no remaining packet list can obey the pressure bound.
        for constant in (False, True):
            left, right = 0, a
            for i, r in slopes:
                mu = threshold if constant else B*i*unit
                start = (self.delta-self.e+mu-self.cap(mu))*a
                down = self.delta-self.e+mu
                for d, slope in ((start+B*a*r, -B*r-down),
                                 (start, B*(a-r)-down)):
                    if slope > 0:
                        left = max(left, Fraction(-d, slope))
                    elif slope < 0:
                        right = min(right, Fraction(d, -slope))
                    elif d <= 0:
                        right = 0
                if left >= right:
                    break
            if left < right:
                return True
        return False
