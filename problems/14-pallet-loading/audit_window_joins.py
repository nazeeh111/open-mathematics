"""Physical local replays of parallel joins at bounded reduced prefix depth."""

from collections import Counter, defaultdict
from random import Random

from join_channels import height, join, physical_cut, runs


def need(ok, *args):
    if not ok:
        raise ArithmeticError(args)


class Reduced:
    def __init__(self, a, b):
        self.width = (b, a)
        self.data = ([], [])
        self.peak = 0

    def step(self, letter):
        typ, r = letter
        d = self.width[typ]
        need(0 <= r < d)
        col = self.data[typ]
        n = 0
        if col and col[-1][0] == r:
            n = col.pop()[1]
        if n + 1 < d:
            col.append((r, n + 1))
        self.peak = max(self.peak, sum(map(len, self.data)))

    def canonical(self, inverse=False):
        out = []
        for k, d in enumerate(self.width):
            for r, n in reversed(self.data[k]) if inverse else self.data[k]:
                out.extend([(k, r)] * (d - n if inverse else n))
        return tuple(out)


def scan(word, a, b):
    z = Reduced(a, b)
    for v in word:
        z.step(v)
    return z


def split(word, a, b, R):
    """Nonempty window pieces. All but a lone short one have height at least 2RP."""
    m = 2 * a * b * R
    n = height(word, a, b)
    windows = []
    i = 0
    h = 0
    for j, (k, r) in enumerate(word):
        h += (a, b)[k]
        if h >= m and n - h >= m:
            windows.append(word[i : j + 1])
            i = j + 1
            n -= h
            h = 0
    if i < len(word):
        windows.append(word[i:])
    need(all(height(w, a, b) < (4 * R + 1) * a * b for w in windows))
    return windows


def flat(pieces):
    return tuple(x for t in pieces for x in t)


def stage(jobs, a, b, L, U, stats):
    """Run independent disjoint vertical jobs in parallel."""
    table = defaultdict(list)
    states = [l for l, r in jobs]
    for i, (l, r) in enumerate(jobs):
        if l == r:
            continue
        events = join(l, r, a, b, L, U)
        for t, x, y in events:
            table[t].append((i, x, y))
    events = []
    for t in sorted(table):
        before = flat(states)
        for j, x, y in table[t]:
            need(states[j] == x, t, j)
            states[j] = y
        after = flat(states)
        events.append((t, before, after))
        stats["local joins sharing a cut"] += len(table[t]) > 1
    need(states == [r for l, r in jobs])
    return events


def normalize(word, a, b, x, step, R, stats):
    periods = (12 * R + 2, 2 * R + 2)
    P = a * b
    s = Reduced(a, b)
    inverse = ()
    first = []
    joins = []
    for part in split(word, a, b, R):
        for letter in part:
            s.step(letter)
        forward = s.canonical()
        slack = height(part, a, b) - height(inverse + forward, a, b)
        need(slack >= 0 and slack % P == 0)
        reserve = ((1, 0),) * (slack // b)
        target = inverse + reserve + forward
        need(sum(runs(part)) <= 10 * R and sum(runs(target)) <= 2 * R + 1)
        first.append((part, target))
        joins.extend([(inverse, "in"), (reserve, "reserve"), (forward, "out")])
        inverse = s.canonical(True)
    next_jobs = []
    for j in range(1, len(joins), 3):
        r = joins[j][0]
        next_jobs.append((r, r))
        z = joins[j + 1][0]
        if j + 2 < len(joins):
            v = z + joins[j + 2][0]
            H = height(v, a, b)
            need(H % P == 0)
            next_jobs.append((v, ((1, 0),) * (H // b)))
        else:
            next_jobs.append((z, z))
    stats["windows"] += len(first)
    stats["second stage pairs"] += max(0, len(first) - 1)
    need(flat([v for u, v in first]) == flat([v for v, u in next_jobs]))
    final = flat([v for u, v in next_jobs])
    events = []
    for jobs, p in zip((first, next_jobs), periods):
        z = x + step * p * P
        if step == 1:
            events += stage(jobs, a, b, x, z, stats)
        else:
            events = stage([(r, l) for l, r in jobs], a, b, z, x, stats) + events
        x = z
    return events, final


def window_join(left, right, a, b, L, extra, stats):
    A = scan(left, a, b)
    B = scan(right, a, b)
    need(A.canonical() == B.canonical() and height(left, a, b) == height(right, a, b))
    R = max(A.peak, B.peak, 1)
    periods = 28 * R + 8
    U = L + periods * a * b + extra
    start, canonical = normalize(left, a, b, L, 1, R, stats)
    finish, other = normalize(right, a, b, U, -1, R, stats)
    need(canonical == other)
    prior = L
    current = left
    for x, old, new in start + finish:
        need(old == current and prior < x <= U, x, prior)
        physical_cut(x, old, new, a, b)
        current = new
        prior = x
        stats["replayed physical changes"] += 1
    need(current == right)
    stats["channel pairs"] += 1
    stats["strict savings"] += sum(runs(left)) + sum(runs(right)) + 1 > periods
    stats["max height"] = max(stats["max height"], height(left, a, b))
    return periods, R


def tests():
    if not __debug__:
        raise RuntimeError("enable assertions")
    c = Counter()
    for n in (20, 80, 160):
        A = tuple((0, j % 3) for j in range(n) for _ in range(3))
        B = tuple((1, j % 2) for j in range(n) for _ in range(2))
        p, R = window_join(A, B, 2, 3, 0, 0, c)
        need(R == 1 and p == 36)
        print(
            "height", 6 * n, "raw periods", 2 * n + 1, "prefix periods", p, flush=True
        )
    rng = Random(1540)
    for a, b in ((1, 3), (2, 3), (3, 4), (3, 5), (4, 5), (5, 7)):
        for j in range(10):
            base = [
                (k, rng.randrange((b, a)[k]))
                for k in [rng.randrange(2) for _ in range(j % 6)]
            ]
            sides = []
            for _ in range(2):
                v = list(base)
                for _ in range(3 * j):
                    k = rng.randrange(2)
                    d = (b, a)[k]
                    r = rng.randrange(d)
                    t = rng.randrange(len(v) + 1)
                    v[t:t] = [(k, r)] * d
                sides.append(tuple(v))
            window_join(*sides, a, b, rng.randrange(40), rng.randrange(10), c)
    print("PASS", dict(c))


if __name__ == "__main__":
    tests()
