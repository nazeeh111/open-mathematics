"""Construct chain DAGs for two tight bar bounds, independently read by corner_check.

For a chosen one- or two-part partition the public functions use no loop
proportional to a wall, period count, quotient, or number of repeated steps.
The default partition is (U,).  A two-part split can be supplied explicitly.
The fixed-dimensional integer program in tight-corners.tex is not run here.
The independent checker never computes F(U) or consumes the random choices.
"""
from fractions import Fraction
from math import gcd
from random import SystemRandom
from typing import NamedTuple

from corner_check import Node, Step, read_corners


class Corner(NamedTuple):
    """Reduced data for one minimizing sign pair. Use corner_cases() to derive it."""
    W: int
    H: int
    a: int
    b: int
    p: int
    q: int
    signs: tuple[int, int]
    g: int
    h: int
    U: int
    V: int

    @property
    def waste(self):
        return self.g * self.h * self.U * self.V

    @property
    def count(self):
        return (self.W * self.H - self.waste) // (self.a * self.b)

    def _charge(self, t, order, sign):
        A, B = (self.a, self.b)[::order]
        x = (sign * self.g * t * pow(A, -1, B)) % B
        y = (-sign * self.h * t * pow(B, -1, A)) % A
        return max(x * A, y * B)

    def weight(self, t):
        """Minimum of the larger charge over both local orders and both signs."""
        if type(t) is not int or not 1 <= t <= self.U:
            raise ValueError("square side outside the auxiliary rectangle")
        score = min(self._charge(t, order, s)
                    for order in (1, -1) for s in (1, -1))
        return Fraction(score, self.a * self.b)

    def partition_cost(self, parts):
        """Cost of the supplied split, an upper bound on F(U)."""
        if (type(parts) is not tuple or not 1 <= len(parts) <= 2
                or not all(type(t) is int and t > 0 for t in parts)
                or sum(parts) != self.U):
            raise ValueError("expected one or two positive parts summing to U")
        return sum(self.weight(t) / t for t in parts)

    def sufficient(self, parts):
        """True proves existence for this partition. False is inconclusive."""
        cost = self.partition_cost(parts)
        ell = (2 * self.V - 1).bit_length()
        return (min(self.p, self.q) >= 2048 * ell and
                self.p * self.q >= 131072 * self.V * cost)


def corner_cases(width, height, side1, side2):
    """All minimizing sign choices with simultaneous positive equality."""
    values = width, height, side1, side2
    if not all(type(n) is int and n > 0 for n in values):
        return ()
    scale = gcd(side1, side2)
    W, H, a, b = (n // scale for n in values)
    if min(a, b) <= 1:
        return ()
    f = W * pow(b, -1, a) % a
    d = H * pow(a, -1, b) % b
    p = (W - f * b) // (a * b)
    q = (H - d * a) // (a * b)
    if min(p, q) < 0:
        return ()

    def minimizing(z):
        x, y = W % z, H % z
        if x * y == 0:
            return ()
        choices = []
        if x + y <= z:
            choices.append((1, x, y))
        if x + y >= z:
            choices.append((-1, z - x, z - y))
        return choices

    result = []
    for sa, xa, ya in minimizing(a):
        for sb, xb, yb in minimizing(b):
            if xa * ya != xb * yb:
                continue
            U = gcd(xa, yb)
            V = gcd(xb, ya)
            g, h = xa // U, yb // U
            signs = (sa, sb)
            if U <= V:
                result.append(Corner(W, H, a, b, p, q, signs, g, h, U, V))
            else:
                result.append(Corner(W, H, b, a, p, q, signs[::-1], g, h, V, U))
    return tuple(result)


class _Shape(NamedTuple):
    u: int
    v: int
    order: int       # +1 cuts v, -1 cuts u
    sign: int        # for leaves, 0 allows either opposite sign pair
    children: tuple[int, ...]


class _Budget(NamedTuple):
    node: int
    p: int
    q: int


def _change(signs, order, epsilon):
    x, y = signs
    return -epsilon * order * x, epsilon * order * y


class _Tree:
    """Topological construction, including binary trees deeper than recursion limits."""

    def __init__(self, case):
        self.case = case
        self.bias = 1 if case.p >= case.q else -1
        self.shapes = []
        self.nodes = []

    def _add(self, shape):
        self.shapes.append(shape)
        return len(self.shapes) - 1

    def _join(self, order, sign, left, right):
        x, y = self.shapes[left], self.shapes[right]
        u, v = (x.u, x.v + y.v) if order == 1 else (x.u + y.u, x.v)
        return self._add(_Shape(u, v, order, sign, (left, right)))

    def _run(self, side, n, order, *, batch=1, required_sign=0, bias=False):
        J = (n + batch - 1) // batch
        height = (J - 1).bit_length()
        k = height // 2
        if bias:
            q = min(self.case.p, self.case.q)
            k = min(k, max(0, q.bit_length() - 8))
        # At each level there are at most two full sublist sizes, plus
        # one rightmost partial sublist.  Keys include the remaining depth.
        stack = [(n, height)]
        refs = {}
        while stack:
            key = stack[-1]
            length, level = key
            if key in refs:
                stack.pop()
                continue
            if length <= batch:
                # Only the initial run uses a batch larger than one.
                shape = _Shape(side, side * length, 1, required_sign, ())
            else:
                left = ((length + batch - 1) // batch // 2) * batch
                kids = (left, level - 1), (length - left, level - 1)
                missing = [child for child in kids if child not in refs]
                if missing:
                    stack.extend(missing)
                    continue
                sign = 1 if level > 2 * k or level % 2 == 0 else -1
                if bias:
                    sign *= self.bias
                refs[key] = self._join(order, sign, refs[kids[0]], refs[kids[1]])
                stack.pop()
                continue
            refs[key] = self._add(shape)
            stack.pop()
        return refs[n, height]

    def _euclid(self, u, v):
        runs = []
        while u and v:
            if u <= v:
                n, v = divmod(v, u)
                runs.append((1, self._run(u, n, 1)))
            else:
                n, u = divmod(u, v)
                runs.append((-1, self._run(v, n, -1)))
        _, tree = runs.pop()
        while runs:
            order, run = runs.pop()
            tree = self._join(order, 1, run, tree)
        return tree

    def strip(self, t, cut):
        C = self.case
        n = C.V // t - 1
        rem = C.V - n * t
        if not 1 <= cut <= t:
            raise ValueError("cut outside its strip")
        last = self._euclid(t, cut)
        if rem > cut:
            last = self._join(1, 1, last, self._euclid(t, rem - cut))
        if not n:
            return last
        charge, sign = min((C._charge(t, 1, e), e) for e in (1, -1))
        batch = C.a * C.b // charge
        first = self._run(t, n, 1, batch=batch, required_sign=sign, bias=True)
        return self._join(1, self.bias, first, last)

    def _record(self, shape, signs, children):
        C = self.case
        a, b = C.a, C.b
        u, v, order, eps, _ = shape
        A, B = (a, b)[::order]
        first, second = signs[::order]
        hsize, vsize = (u, v)[::order]
        a_inv, b_inv = pow(A, -1, B), pow(B, -1, A)
        f = first * C.g * hsize * b_inv % A
        d = second * C.h * hsize * a_inv % B
        r = second * C.g * vsize * a_inv % B
        z = first * C.h * vsize * b_inv % A
        if not children:
            # The specified signs have already been reached.  The empty
            # rectangles all have size (g*u, h*u).
            copies = v // u
            alpha = (f * B + eps * C.g * u) // A
            beta = (d * A - eps * C.h * u) // B
            p = copies * alpha // B
            q = copies * beta // A
            steps = (Step(alpha, beta, copies),)
        else:
            rs = [second * C.g * size * a_inv % B for size, _ in children]
            zs = [first * C.h * size * b_inv % A for size, _ in children]
            ps = [kid.p + 1 for _, kid in children]
            qs = [kid.q + 1 for _, kid in children]
            p = sum(rs) // B + (sum(ps) if eps > 0 else max(ps))
            q = sum(zs) // A + (max(qs) if eps > 0 else sum(qs))
            steps = tuple(Step(x + eps * B * px, y - eps * A * qy, 1, kid.node)
                          for x, y, px, qy, (_, kid) in zip(rs, zs, ps, qs, children))
        W = f * B + (r + p * B) * A
        H = d * A + (z + q * A) * B
        self.nodes.append(Node(W, H, A, steps))
        return _Budget(len(self.nodes) - 1, p, q)

    def _terminal(self, shape, signs):
        eps = shape.sign or signs[1]
        current = (-eps, eps)
        leaf = shape._replace(sign=eps)
        budget = self._record(leaf, current, ())
        # Build single-child sign changes from the leaf toward its parent.
        for side, step_sign in ((0, 1), (1, -1)):
            if current[side] != signs[side]:
                current = _change(current, 1, step_sign)
                wrapper = shape._replace(sign=step_sign)
                budget = self._record(wrapper, current, ((shape.v, budget),))
        return budget

    def materialize(self, root):
        # Each shape has one parent signature per occurrence modulo sharing.
        # Propagate the needed signs first, then write children before parents.
        C = self.case
        needed = [set() for _ in self.shapes]
        needed[root].add(C.signs)
        for i in range(root, -1, -1):
            shape = self.shapes[i]
            for signs in needed[i]:
                for child in shape.children:
                    needed[child].add(_change(signs, shape.order, shape.sign))
        built = {}
        for i, shape in enumerate(self.shapes):
            for signs in sorted(needed[i]):
                if not shape.children:
                    built[i, signs] = self._terminal(shape, signs)
                    continue
                changed = _change(signs, shape.order, shape.sign)
                axis = 1 if shape.order == 1 else 0
                children = tuple((self.shapes[j][axis], built[j, changed])
                                 for j in shape.children)
                built[i, signs] = self._record(shape, signs, children)
        final = built[root, C.signs]
        if final.p > C.p or final.q > C.q:
            return None
        self.nodes[-1] = self.nodes[-1]._replace(width=C.W, height=C.H)
        cert = tuple(self.nodes)
        if read_corners(C.W, C.H, C.a, C.b, cert).waste != C.waste:
            raise ArithmeticError("unexpected waste after lifting")
        return cert


def corner_certificate(case, *, parts=None, cuts=None):
    """Try specified cuts, defaulting to the ordinary Euclidean choice s=t.

    The order of parts matches cuts, each in the range from 1 to its part.
    None means only that the selected construction did not fit.
    """
    parts = (case.U,) if parts is None else parts
    case.partition_cost(parts)
    cuts = parts if cuts is None else cuts
    if (type(cuts) is not tuple or len(cuts) != len(parts)
            or not all(type(x) is int for x in cuts)):
        raise ValueError("supply one integer cut per part")
    builder = _Tree(case)
    roots = [builder.strip(t, s) for t, s in zip(parts, cuts)]
    root = roots[0] if len(roots) == 1 else builder._join(-1, builder.bias, *roots)
    return builder.materialize(root)


def try_corners(case, *, parts=None, attempts=12, rng=None):
    """Try the Euclidean choice and then bounded independent uniform cuts.

    For a supplied partition satisfying case.sufficient(parts), the failure
    probability after k random tries is at most (2/3)**k with uniform draws.
    Supply a seeded random.Random for reproducible tests. Failure is not a NO.
    """
    if type(attempts) is not int or attempts < 0:
        raise ValueError("attempts must be a nonnegative integer")
    parts = (case.U,) if parts is None else parts
    cert = corner_certificate(case, parts=parts)
    if cert is not None:
        return cert
    if rng is None:
        rng = SystemRandom()
    for _ in range(attempts):
        cuts = tuple(rng.randrange(1, t + 1) for t in parts)
        cert = corner_certificate(case, parts=parts, cuts=cuts)
        if cert is not None:
            return cert
    return None
