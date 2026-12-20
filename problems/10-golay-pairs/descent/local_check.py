"""Check local divisions, erasure and signed delay groups on real words.

Matrix polynomials are sparse maps to row-major tuples of four integers.
During a split we may multiply by a p-unit. No rational reconstruction
or numerical evaluation of the delay variable is used.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

I = (1, 0, 0, 1)
J = (0, -1, 1, 0)
O = (0, 0, 0, 0)


def rotation(a, b):
    return a, -b, b, a


def mm(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def mod(A, p):
    return tuple(x % p for x in A)


def reduce_poly(P, p):
    return {i: mod(a, p) for i, a in P.items() if any(mod(a, p))}


def multiply(*args):
    ret = {0: I}
    for poly in args:
        a = {}
        for (i, A), (j, B) in product(ret.items(), poly.items()):
            c = a.get(i + j, O)
            a[i + j] = tuple(x + y for x, y in zip(c, mm(A, B)))
        ret = {i: b for i, b in a.items() if any(b)}
    return ret


def delay(d):
    assert d > 0
    return {0: (1, 0, 0, 0), d: (0, 0, 0, 1)}


def ordp(n, p):
    assert n > 0
    return 1 + ordp(n // p, p) if not n % p else 0


def split(t, p):
    a, b = t.denominator, t.numerator
    while (a * a + b * b) % (p * p) == 0:
        assert p > 2 and a % p
        c = b * pow(a, -1, p) % p
        assert not (1 + c * c) % p and (1 + c * c) % (p * p)
        yield rotation(1, c)
        assert not (a + b * c) % p and not (b - a * c) % p
        a, b = (a + b * c) // p, (b - a * c) // p
        assert a % p and (b - c * a) % p == 0
    yield rotation(a, b)


@dataclass
class Factor:
    value: dict
    left: int
    right: int
    span: int
    kind: str
    groups: tuple = ()


def tokens(w, d, p):
    assert len(d) == len(w) - 1
    for i, t in enumerate(w):
        for A in split(t, p):
            a, b = A[:2]
            tag = "mark" if not (a * a + b * b) % p else "unit"
            yield Factor({0: A}, i, i, 0, tag)
        if i < len(d):
            yield Factor(delay(d[i]), i, i + 1, d[i], "delay")


def centered(arc, p):
    """Check a unit constant rotation times one centered shear."""
    assert arc.span % 2 == 0
    L = arc.span // 2
    r = {i - L: A for i, A in reduce_poly(arc.value, p).items()}
    a, b, c, d = r[0]
    assert mod(rotation(a, c), p) == r[0] and (a * a + c * c) % p
    T = rotation(a, b)
    s0 = None
    for i, A in r.items():
        if not i:
            continue
        # Multiply by the transpose of the center, dropping a unit.
        x, y, z, u = mod(mm(T, A), p)
        assert x and (u + x) % p == 0 and y == z
        s = y * pow(x, -1, p) % p
        assert not (s * s + 1) % p
        if s0 is None:
            s0 = s
        assert s == s0 and r[-i] == tuple(-x % p for x in A)
    return r[0]


def erased(interior, d, p):
    """Erase nonconstant shears and track disjoint signed sums."""
    stack = []
    swap = False
    groups = []
    ordinary = []
    for f in interior:
        if f.kind == "delay":
            ordinary.append(f.value)
            run = [(f.left, -1 if swap else 1)]
            if stack and isinstance(stack[-1], list):
                run = stack.pop() + run
            if sum(d[j] * s for j, s in run):
                stack.append(run)
            else:
                groups.append(tuple(run))
        else:
            assert f.kind in ("unit", "arc")
            A = centered(f, p) if f.kind == "arc" else mod(f.value[0], p)
            ordinary.append({0: A})
            if swap:
                A = mod(mm(J, A), p)
                swap = False
            if stack and isinstance(stack[-1], tuple):
                A = mod(mm(stack.pop(), A), p)
            assert (A[0] * A[3] - A[1] * A[2]) % p
            if not A[0]:
                swap = True
            elif A[1]:
                stack.append(A)
    assert not any(isinstance(q, list) for q in stack)
    poly = reduce_poly(multiply(*ordinary), p)
    assert len(poly) == 1
    A = next(iter(poly.values()))
    assert mod(rotation(A[0], A[2]), p) == A
    return tuple(groups)


def matching(w, d, p, reverse=False):
    """Choose the first or last admissible consecutive marks at each step."""
    pending = list(tokens(w, d, p))
    masses = [ordp(x.denominator, p) for x in w]
    total = sum(masses)
    trace = []
    for step in range(total):
        marks = [i for i, f in enumerate(pending) if f.kind == "mark"]
        options = list(zip(marks, marks[1:]))
        for i, j in options[::-1] if reverse else options:
            val = multiply(*(f.value for f in pending[i : j + 1]))
            if reduce_poly(val, p):
                continue
            inside = pending[i + 1 : j]
            left, right = pending[i].left, pending[j].right
            depth = 1 + sum(left <= l and r <= right for l, r in trace)
            assert sum(masses[left : right + 1]) >= depth
            trace.append((left, right))
            span = sum(f.span for f in inside)
            divided = {k: tuple(x // p for x in m) for k, m in val.items()}
            groups = erased(inside, d, p) + sum((f.groups for f in inside), ())
            arc = Factor(divided, left, right, span, "arc", groups)
            centered(arc, p)
            pending[i : j + 1] = [arc]
            break
        else:
            raise AssertionError(("no connection", w, d, p, step))
    arcs = [f for f in pending if f.kind == "arc"]
    assert sum(sum(masses[a.left : a.right + 1]) for a in arcs) == total
    for a in arcs:
        inds = range(a.left, a.right)
        assert sum(d[j] for j in inds) == a.span
        assert sorted(i for group in a.groups for i, s in group) == list(inds)
        assert all(
            len(group) >= 2 and sum(d[i] * s for i, s in group) == 0
            for group in a.groups
        )
        signs = sum(abs(t) == 1 for t in w[a.left : a.right + 1])
        assert 2 * len(a.groups) >= signs
        assert sum(masses[a.left : a.right + 1]) == sum(
            a.left <= l and r <= a.right for l, r in trace
        )
    return [(a.left, a.right) for a in arcs], trace


def ordinary(delays, word):
    val = {0: I}
    assert len(delays) == len(word) + 1
    for i, t in enumerate(word):
        val = multiply(val, delay(delays[i]), {0: rotation(t.denominator, t.numerator)})
    return multiply(val, delay(delays[-1]))


def exact_division(word, d, p, b):
    q = multiply(
        {0: rotation(word[0].denominator, word[0].numerator)}, ordinary(d, word[1:-1])
    )
    ans = multiply(q, {0: rotation(word[-1].denominator, word[-1].numerator)})
    return not reduce_poly(ans, p**b)


def tests():
    # At 2 a child can reduce to a constant interchange times a monomial.
    a = (F(1), F(1, 4), F(-1))
    b = (F(1), *a, F(-1))
    assert exact_division(b, [1] * 4, 2, 2)
    assert matching(b, [1] * 4, 2) == ([(0, 4)], [(1, 3), (0, 4)])
    C = multiply(
        {0: rotation(1, 1)},
        delay(1),
        {0: rotation(4, 1)},
        delay(1),
        {0: rotation(1, -1)},
    )
    assert reduce_poly({k: tuple(x // 2 for x in m) for k, m in C.items()}, 2) == {
        1: mod(J, 2)
    }
    # The two nested arcs can project to precisely the same interval.
    a = (F(7), F(1, 25), F(-7))
    assert exact_division(a, [1] * 2, 5, 2)
    assert matching(a, [1] * 2, 5) == ([(0, 2)], [(0, 2), (0, 2)])
    # All three tests below change the predicted divisibility.
    bad = (a, (F(7), F(1, 25), F(7)), (F(7), F(1), F(1, 25), F(4), F(-7)))
    for w, d in zip(bad, ([1, 2], [1, 1], [1, 1, 1, 1])):
        assert not exact_division(w, d, 5, 2)
        try:
            matching(w, d, 5)
        except AssertionError as err:
            assert err.args[0][0] == "no connection"
        else:
            raise AssertionError("invalid input passed")
    print(
        "constant interchange at two, nested split at five and three perturbations passed"
    )


if __name__ == "__main__":
    tests()
