"""Exact Laurent identities and direct distance tests for the twelve-block construction."""
from collections import Counter, defaultdict
from functools import cache
from operator import sub
from random import Random

SEED = (0, 5, 8, 2, 10, 4, 7, 1, 9, 3, 6, 11)
TAILS = (
    (0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 0, 1), (1, 0, 0, -1, 0, 1),
    (0, 0, 1, 0, 1, 0), (0, 0, 1, 0, 1, 0),
    (0, 0, 1, 0, 1, 1), (0, 0, 1, 1, 0, 1),
    (1, 1, 0, 1, 0, 1), (1, 1, 0, 1, 0, 1),
    (1, 1, 1, 1, 1, 0), (0, 0, 2, 1, 1, 1),
)


def distance(p, s):
    return sum(map(abs, map(sub, p, p[s:]+p[:s])))


def symbol(r):
    e = r % 2
    h = TAILS[r] + TAILS[r][::-1]
    assert sum(h) + e == r

    def b(i):
        q, j = divmod(i, 12)
        return q*r + sum(h[:j])

    def low(j, m):
        return int(SEED[(j+m) % 12] < SEED[j])

    matrix = []
    for t in range(2, 6):
        left, right = [], []
        for j in range(2, 6):
            u = low(j, -t-1) - low(j, -t)
            v = low(j, t+1) - low(j, t)
            left.append((u, b(j)-b(j-t)+e*(t == j and SEED[j] >= 6)))
            right.append((v, b(j+t+1)-b(j)))
        matrix.append(left+right)
    return matrix + [[(c, -k) for c, k in row[4:]+row[:4]] for row in matrix]


def determinant(matrix):
    # Direct Leibniz expansion, no polynomial packages or numeric tolerances.
    n = len(matrix)
    terms = Counter()
    def expand(sigma, sign, degree):
        if len(sigma) == n:
            terms[degree] += sign
            return
        for j, (c, k) in enumerate(matrix[len(sigma)]):
            if c and j not in sigma:
                factor = c * (-1)**sum(m > j for m in sigma)
                expand(sigma+[j], sign*factor, degree+k)
    expand([], 1, 0)
    return {k: v for k, v in terms.items() if v}


def inverse(matrix):
    assert determinant(matrix) == {0: 1}
    def entry(i, j):
        m = [row[:i]+row[i+1:] for row in matrix[:j]+matrix[j+1:]]
        return {k: (-1)**(i+j)*v for k, v in determinant(m).items()}
    out = [[entry(i, j) for j in range(8)] for i in range(8)]
    for i, row in enumerate(matrix):
        for j in range(8):
            product = Counter()
            for l, (v, m) in enumerate(row):
                for k, c in out[l][j].items():
                    product[k+m] += c*v
            assert {k: v for k, v in product.items() if v} == ({0: 1} if i == j else {})
    return out


@cache
def inverse_for(r):
    return inverse(symbol(r))


def changes(w, r, target):
    goal = [defaultdict(int, v) for v in target]
    steps = [{i: f[i+1]-f[i] for i in range(w)} for f in goal]
    steps += [{i: f[w-1-i] for i in range(w)} for f in steps]
    hist = [Counter() for j in range(8)]
    for i, row in enumerate(inverse_for(r)):
        for d, vals in zip(row, steps):
            for k, c in d.items():
                for x, v in vals.items():
                    if v:
                        hist[i][x+k] += c*v
    for i in range(4):
        assert hist[i] == Counter({w-1-k: v for k, v in hist[i+4].items()})
        assert not sum(hist[i].values())
    return [{k: v for k, v in h.items() if v} for h in hist[:4]]


def layout(w, r):
    n = 12*w+r
    widths = [w+v for v in TAILS[r]+TAILS[r][::-1]]
    mid = n//2
    start = [sum(widths[j] for j in range(12) if SEED[j] < p)
             + (r % 2)*(p >= 6) for p in SEED]
    offsets = [(2*SEED[j]-11)*w - start[j] + start[11-j] for j in range(6)]
    return widths, start, offsets, [mid] if r % 2 else []


def arrange(w, r, plan):
    widths, start, offsets, tail = layout(w, r)
    out = [None]*12
    for j, (a, b) in enumerate(plan):
        v = widths[j]
        assert sorted(a) == sorted(b) == list(range(v))
        out[j] = [start[j]+(z+offsets[j]) % v for z in a]
        out[11-j] = [start[11-j]+z for z in b[::-1]]
    ranks = sum(out, [])+tail
    assert sorted(ranks) == list(range(12*w+r))
    return ranks


def blank(v, offset):
    # Keep all values that wrap at fixed leading positions.
    cap = [i for i in range(v) if not 0 <= i+offset < v]
    return cap+[i for i in range(v) if i not in cap]


def baseline(w, r):
    widths, start, offsets, _ = layout(w, r)
    return [blank(v, k) for v, k in zip(widths, offsets)]
def rotations(displacement):
    items = defaultdict(list)
    for i, d in displacement.items():
        items[d].append(i)
    groups = []
    # Equal magnitudes first. A size 2a rotation consumes a of either sign.
    for a in list(items):
        if a <= 0:
            continue
        while len(items[a]) >= a and len(items[-a]) >= a:
            groups.append((a, [items[a].pop() for _ in range(a)] +
                           [items[-a].pop() for _ in range(a)]))
    for a in sorted((k for k in items if k > 0), reverse=True):
        for b in sorted((-k for k in items if k < 0), reverse=True):
            while len(items[a]) >= b and len(items[-b]) >= a:
                groups.append((a, [items[a].pop() for _ in range(b)] +
                               [items[-b].pop() for _ in range(a)]))
    remainder = [x for v in items.values() for x in v]
    bound = max(map(abs, displacement.values()), default=0)
    assert len(remainder) <= 3*bound**2
    assert sum(displacement[x] for x in remainder) == 0
    return groups, remainder


def assign(w, v, offset, level, displacement, gap, margins):
    a, b = [None]*v, [None]*v
    free = set(range(v))
    cursor = 0
    for i in range(v):
        if not 0 <= i+offset < v:
            a[cursor] = b[cursor] = i
            free.remove(i)
            cursor += 1

    def swap(i, j, d, lo):
        assert a[i] is a[j] is None and i != j
        hi = lo+abs(d)
        if d < 0:
            lo, hi = hi, lo
        free.remove(lo)
        free.remove(hi)
        b[i], a[i], b[j], a[j] = lo, hi, hi, lo

    # Long exchanges use the two runs of the proof.
    tail = v
    if level:
        length = (2*abs(level)+w-1)//w
        step, extra = divmod(abs(level), length)
        origin = min(free)
        assert step > 0 and (length == 1 or step >= w//4-1)
        for i in range(length):
            d = step+(i >= length-extra)
            tail -= 1
            swap(cursor, tail, d if level > 0 else -d, origin+i)
            cursor += 1

    def runs():
        pool = []
        for i in sorted(free):
            if not pool or pool[-1][-1]+1 != i:
                pool.append([])
            pool[-1].append(i)
        return pool

    groups, remainder = rotations(displacement)
    reserve = 4*len(remainder)+2*max(map(abs, displacement.values()), default=0)+1
    longest = max(runs(), key=len)
    assert reserve <= len(longest), (reserve, len(longest))
    reserve_start = longest[0]
    reserve_end = reserve_start+reserve
    for i in remainder:
        d = displacement[i]
        lo = next(l for l in range(reserve_start, reserve_end-abs(d))
                  if l in free and l+abs(d) in free)
        swap(i, cursor, d, lo)
        cursor += 1
    assert cursor <= gap and v-tail <= gap, (cursor, v-tail, gap)
    # Exclude even the unused part of the reserved labels.
    pool = sorted(z for z in free if z < reserve_start or z >= reserve_end)
    a0 = 0
    for shift, positions in groups:
        k = len(positions)
        while a0+k <= len(pool) and pool[a0+k-1] != pool[a0]+k-1:
            a0 += 1
        assert a0+k <= len(pool), (a0, k, len(pool))
        x = pool[a0]
        a0 += k
        for j, i in enumerate(positions):
            assert a[i] is None
            b[i], a[i] = x+j, x+(j+shift) % k
            free.remove(x+j)
    margins.append((len(longest)-reserve, gap-cursor, gap-(v-tail), len(pool)-a0))
    for i in range(v):
        if a[i] is None:
            a[i] = b[i] = free.pop()
    assert not free
    assert all(a[i]-b[i] == displacement.get(i, 0) for i in range(gap, v-gap))
    return a, b


def bit_distance(p):
    # Compare all pairs by the first differing bit. The subsequent weighted
    # difference is on the line, with cyclic indexing only on the arguments.
    width = len(p)
    planes = []
    for j in range(len(p).bit_length()):
        raw = bytearray((len(p)+7)//8)
        for i, v in enumerate(p):
            raw[i//8] |= ((v >> j) & 1) << (i % 8)
        planes.append(int.from_bytes(raw, "little"))
    mask = (1 << width)-1

    def measure(s):
        right = [((z >> s) | (z << (width-s))) & mask for z in planes]
        larger = 0
        for x, y in zip(planes, right):
            larger = (larger & ~(x ^ y)) | (x & ~y)
        return 2*sum(((x & larger).bit_count() - (y & larger).bit_count()) << j
                     for j, (x, y) in enumerate(zip(planes, right)))
    return measure


def exercise(w, r, H, seed, signed, sample=False):
    n = 12*w+r
    gap = H//2
    rng = Random(seed)
    widths, start, offsets, _ = layout(w, r)
    ref = arrange(w, r, [(x, x) for x in baseline(w, r)])
    centers = [distance(ref, t*w+w//2)//2 for t in range(2, 6)]
    base = (n*(n+1)+1)//6
    levels0 = [base+(u*(w//6) if signed else 0) for u in (-3, 1, 4, -2)]
    x, y, z, t = [b-v for b, v in zip(levels0, centers)]
    levels = [x+2*y+3*(z+t), y+2*(z+t), z+t, t, 0]
    if signed:
        # Independently signed runs. Check sharp jumps at both ends as well.
        goal = []
        for j in range(4):
            f = {}
            for i in range(H, w-H+1):
                if i == H or rng.randrange(24) == 0:
                    value = rng.randrange(-2, 3)
                f[i] = value
            f[H] = (-1)**j*2
            f[w-H] = -f[H]
            goal.append(f)
    else:
        goal = [{i: rng.randrange(2) if j else i % 2
                 for i in range(H, w-H+1)} for j in range(4)]
    assert all(goal)
    diffs = [{}, {}] + changes(w, r, goal)
    plan = []
    margins = []
    for j in range(6):
        m = widths[j]
        assert all(gap <= i < m-gap for i in diffs[j])
        plan.append(assign(w, m, offsets[j], ([0]+levels)[j], diffs[j], gap, margins))
    p = arrange(w, r, plan)
    total = 0
    measure = bit_distance(p)
    for j, targets in enumerate(goal):
        for i in ([H, H+1, w//2, w-H] if sample else range(H-16, w-H+17)):
            s = (j+2)*w+i
            want = 2*(levels0[j]+targets.get(i, 0))
            actual = measure(s)
            if i in (H-16, H, w//2, w-H, w-H+16):
                assert actual == distance(p, s)
            assert actual == want, (n, i, s, actual, want)
            total += 1
    assert distance(p, 1) < n*n//4
    return total, [min(v) for v in zip(*margins)]


if __name__ == "__main__":
    assert [distance(SEED, t) for t in range(1, 7)] == [70]+[48]*5
    test_rng = Random(12)
    for n in range(1, 90):
        p = test_rng.sample(range(n), n)
        fast = bit_distance(p)
        assert all(fast(s) == distance(p, s) for s in range(n))
    total = 0
    for r in range(12):
        count, spares = exercise(2400, r, 594, 700+r, False)
        signed, spare2 = exercise(3000, r, 744, 912+r, True)
        total += count+signed
        print(f"r={r:2} determinant 1, inverse checked, {count}+{signed} distances"
              f", min spare capacities {spares} and {spare2}")
    print(f"{total} selected shifts checked in 24 permutations")
