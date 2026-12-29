"""Independently reproduce the arithmetic trace and the geometric charge.

Small boards and words come from the earlier independent audit. Additional
inputs stress long Euclidean runs and a deep accelerated Farey search.
"""
from contextlib import redirect_stdout
from dataclasses import dataclass
from io import StringIO
from itertools import product
from math import gcd
from random import Random
import json
import sys

import audit_kernel
import audit_scans

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def magnitude(x):
    if isinstance(x, tuple):
        return max(map(magnitude, x), default=0)
    return abs(x)


def join(x, y):
    return x[0]+y[0], max(x[1], y[1])


def row(count, *values):
    return count, magnitude(values)


def ediv(x, y):
    return (x - x % abs(y))//y if y else 0


def emod(x, y):
    return x % abs(y) if y else x


@dataclass(frozen=True)
class Word:
    val: object
    stats: tuple

    def __getitem__(self, i):
        return op(self.val[i], self)

    def __add__(self, y):
        return op(self.val+y.val, self, y)

    def __mul__(self, y):
        return op(self.val*y.val, self, y)

    def __sub__(self, y):
        return op(self.val-y.val, self, y)

    def sub(self, y):
        return op(max(0, self.val-y.val), self, y)

    def __floordiv__(self, y):
        return op(ediv(self.val, y.val), self, y)

    def __mod__(self, y):
        return op(emod(self.val, y.val), self, y)

    def __and__(self, y):
        return op(self.val and y.val, self, y)

    def __or__(self, y):
        return op(self.val or y.val, self, y)

    def __le__(self, y):
        return op(self.val <= y.val, self, y)

    def __lt__(self, y):
        return op(self.val < y.val, self, y)

    def same(self, y):
        return op(self.val == y.val, self, y)

    def low(self, y):
        return op(min(self.val, y.val), self, y)

    def high(self, y):
        return op(max(self.val, y.val), self, y)

    def signed(self):
        return op(self.val, self)

    def nat(self):
        return op(max(self.val, 0), self)

    def select(self, x, y):
        return op(x.val if self.val else y.val, self, x, y)

    def divides(self, y):
        return (y % self).same(op(0))


def op(v, *parents, extra=(0, 0)):
    stats = join(row(1, v), extra)
    for arg in parents:
        stats = join(stats, arg.stats)
    return Word(v, stats)


def bundle(*args):
    return op(tuple(x.val for x in args), *args)


def euclid(x, y):
    a, b = x, y
    s, t, u, v = 1, 0, 0, 1
    fuel = 2*max(1, x.bit_length())
    stats = (0, 0)
    while True:
        q, r = divmod(b, a) if a else (0, b)
        new = u-q*s, v-q*t
        stats = join(stats, row(16, fuel, a, s, t, b, u, v, q, r, q*s, q*t, *new))
        if not a:
            assert b == gcd(x, y) and x*u+y*v == b
            return (b, u, v), stats
        assert fuel > 0
        fuel -= 1
        a, s, t, b, u, v = r, *new, a, s, t


def common(x, y):
    values, stats = euclid(x.val, y.val)
    return op(values[0], x, y, extra=stats)


def inverse(x, y):
    values, stats = euclid(x.val, y.val)
    return op(emod(values[2], x.val), x, y, extra=stats)


def companion(x, y):
    return (inverse(x, y)*y.signed()-common(x, y).signed())//x.signed()


def mirror(z):
    l, q, h, r = z
    return -h, r, -l, q


def trial(N, A, a, z):
    l, q, h, r = z
    x = A*q-a*l
    y = a*h-A*r
    u = ediv(x-1, y)
    v = ediv(N-q, r)
    k = min(u, v)
    new = l+k*h, q+k*r, h, r
    return new, y < x, row(28, N, A, a, z, A*q, a*l, a*h, A*r, x, y,
                          x-1, u, N-q, v, k, k*h, k*r, new)


def interval(K, x, y):
    u = inverse(x, y)
    k, a, A = K.val, x.val, u.val
    f = 2*max(1, a.bit_length())
    N = 2*k
    stats = row(12, k, a, A, N, f//2-1, f//2, f, 1)
    if a <= N:
        return op((0, 0, 0, 0), K, x, u, extra=stats)
    z = (0, 1, 1, 1)
    while True:
        _, q, _, r = z
        z1, take, l = trial(N, A, a, z)
        z2, _, h = trial(N, -A, a, mirror(z))
        stats = join(stats, join(row(8, f, q+r), join(l, h)))
        if f == 0 or N < q+r:
            break
        z = z1 if take else mirror(z2)
        assert max(map(abs, z)) <= N
        f -= 1
    return op(z, K, x, u, extra=stats)


def sides(K, a, b, z):
    twice = op(2)*K
    t = (b.signed()-(twice+op(1)).signed())//a.signed()
    c = (b.signed()-t*a.signed()).nat()
    u = inverse(a, b)
    v = companion(a, b)-t*u
    low = bundle(a, c, u, v)
    l, q, h, r = [z[i] for i in range(4)]
    high = bundle((q+r).nat(), (op(2).signed()*q+r).nat(), l+h, op(2).signed()*l+h)
    return (a <= twice).select(low, high)


def mark(K, m, w):
    r = w % m
    return (r <= K).select(r.signed(), r.signed()-m.signed())


def wall(K, a, b, w, t):
    x = mark(K, a, w)
    y = mark(K, b, w)
    base = (x-y)*inverse(a, b)
    index = (w.signed()-y-b.signed()*base)//(a.signed()*b.signed())
    level = (x-y)*t[2]+index*t[0].signed()
    return (y+t[1].signed()*level).nat()


def convert(P, K):
    W, H, a, b, _ = [P[i] for i in range(5)]
    g = interval(K, a, b)
    t = sides(K, a, b, g)
    x, y = wall(K, a, b, W, t), wall(K, a, b, H, t)
    n = (x*y).sub(K)//(t[0]*t[1])
    fresh = bundle(x, y, t[0], t[1], n)
    return (b <= op(2)*K).select(P, fresh)


def sorted_board(P):
    return bundle(P[0].high(P[1]), P[0].low(P[1]), P[2], P[3], P[4])


def normalize(P):
    g = common(P[2], P[3])
    u = P[2]//g
    v = P[3]//g
    return bundle(P[0]//g, P[1]//g, u.low(v), u.high(v), P[4])


def ready(P, K):
    w, h, a, b, n = [P[i] for i in range(5)]
    return ((op(0) < w) & ((op(0) < h) & ((op(0) < a) & ((a <= b) &
            (common(a, b).same(op(1)) & ((op(0) < n) & (w*h).same(n*(a*b)+K)))))))


def bar(w, h, m):
    x, y = w % m, h % m
    return (x*y).low(m.sub(x)*m.sub(y))


def tested(P, K):
    return (bar(P[0], P[1], P[2]) <= K) & (bar(P[0], P[1], P[3]) <= K)


def fill(a, b, h):
    return ((h.signed()*inverse(b, a)) % b.signed()).nat()*a <= h


def perfect(P):
    w, h, a, b = [P[i] for i in range(4)]
    return (fill(a, b, w) & fill(a, b, h)) & (
        (a.divides(w) | a.divides(h)) & (b.divides(w) | b.divides(h)))


def long(P):
    v = P[2]*P[3]
    x, y = P[0]//v, P[1]//v
    t = op(30)*P[2]
    return (op(3) <= x) & ((op(3) <= y) & ((t <= x) | (t <= y)))


def removed(P, K):
    w, h, a, b = [P[i] for i in range(4)]
    m = h//a+b
    q = h//(a*b)
    d = op(4)*m+op(4)
    duration = op(2)*(op(2)*m+q*d)
    retain = (K+op(1))*(duration+op(6))
    return (w//(a*b)).sub(retain)


def cut(P, K):
    w, h, a, b, n = [P[i] for i in range(5)]
    r = removed(P, K)
    thin = r.same(op(0)) | fill(a, b, h)
    short = bundle(w.sub(r*(a*b)), h, a, b, n.sub(r*h))
    small = thin.select(op(short.val, short), op(False))
    tall = op(3)*(a*b) <= h
    middle = long(P).select(op(False), tall.select(op(P.val, P), small))
    easy = a.same(b) | (long(P) & tested(P, K))
    return easy.select(op(True), middle)


def front(data):
    p = normalize(bundle(*(op(x) for x in data)))
    K = (p[0]*p[1]).sub(p[4]*(p[2]*p[3]))
    transformed = cut(sorted_board(convert(p, K)), K)
    changed = tested(p, K).select(transformed, op(False))
    complete = perfect(p).select(op(True), op(False))
    positive = K.same(op(0)).select(complete, changed)
    answer = ready(p, K).select(positive, op(False))
    bound = op(1).high(K)
    return answer.val, bound.val, join(answer.stats, bound.stats)

def reader(answer, K, digits):
    m = len(digits)
    parse_work = 16*(m//2+1) + 8*(m+1)
    peak = max(2, m, K)
    pairs = [digits[i:i+2] for i in range(0, m, 2)]
    if any(p not in ("00", "01", "10") for p in pairs):
        return False, (parse_work+24, peak)
    if isinstance(answer, bool):
        return answer and not pairs, (parse_work+24, peak)
    w, h, a, b, n = answer
    peak = max(peak, w, h, a, b, n, w*h, a*b, n*a*b, n*a*b+K, n+K, w+h+w*h)
    cost = parse_work+24
    if not (a and b and w*h == n*a*b+K and len(pairs) == n+K):
        return False, (cost, peak)
    free = set(product(range(w), range(h)))
    cost += 8*(w+h+w*h)
    for letter in pairs:
        if not free:
            return False, (cost+8, peak)
        cost += 64*(1+len(free))
        x, y = min(free, key=lambda p: (p[1], p[0]))
        u, v, c = {"00": (a,b,1), "01": (b,a,1), "10": (1,1,0)}[letter]
        erase = set(product(range(x, x+u), range(y, y+v)))
        peak = max(peak, x+u, y+v, len(free-erase)+u*v)
        if c > n or not erase <= free:
            return False, (cost, peak)
        n -= c
        free.difference_update(erase)
    return not n and not free, (cost+8*(len(free)+1), peak)


def send(z, digits, expected=None, external=False):
    answer, K, f = front(z)
    kind = int(answer) if isinstance(answer, bool) else 2
    output = (audit_kernel.YES if answer else audit_kernel.NO) if kind != 2 else answer
    if external:
        assert audit_kernel.kernel(z) == (K, output, kind)
    accepted, g = reader(answer, K, digits)
    if expected is not None:
        assert expected == accepted, (z, digits, expected, accepted)
    ticks, peak = join(f, g)
    peak = max(peak, ticks)
    price = ticks*(max(1, peak.bit_length())+1)**2
    row = [*z, int(accepted), ticks, peak, price, *f, K, kind, *output, *map(int, digits)]
    print(json.dumps(row, separators=(",", ":")))


def samples():
    stream = StringIO()
    with redirect_stdout(stream):
        audit_scans.main()
    for line in stream.getvalue().splitlines():
        r = json.loads(line)
        send(r[:5], "".join(map(str, r[7:])), bool(r[5]), True)
    rng = Random(55141)
    for _ in range(160):
        a, b = sorted(rng.sample(range(1, 10**5), 2))
        k = rng.randrange(1, 1+a//2)
        z = (a*b+k, 1, a, b, 1)
        send(z, rng.choice(("", "1", "00", "1101")), False)
    for count in (37, 97, 353, 701, 1051):
        a, b = 1, 1
        for _ in range(count):
            a, b = b, a+b
        for k in ((a-1)//2, a//3, 17):
            send((a*b+k, 1, a, b, 1), "", False)
    for k in (0, 1, 2, 3, 4):
        z = [1, 1, 1, 1, 1]
        z[k] = 0
        send(z, "", False)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    samples()
