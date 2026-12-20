"""A large exact example of the reference step, stored as finite arithmetic runs.

The short template was supplied in an independent automated check of the proof.
We verify its assumptions at the indicated shifts. We then assemble an actual
permutation with 45 decimal digits in its order, validating both partitions.
All distance evaluations sum absolute differences of the runs from scratch.
This exercises Section 3 only and makes no claim about unselected shifts.
"""
from baseline import dx
from collections import defaultdict

rho = (0, 3, 2, 20, 10, 11, 22, 8, 18, 5, 12, 23,
       21, 15, 6, 19, 13, 7, 17, 16, 14, 9, 1, 4)
B = 24
b = 2*B
y = 7
good = {5, 7, 12, 17, 19}
A = {i for i in range(B) if rho[i] < y}
P = 10**24
K = 10**19 * P
N = b*K
J = 100*b*b*P
l = P//4
Y = 2*K*y


def overlap(h):
    return sum((i+h) % B in A for i in A)


def validate():
    assert sorted(rho) == list(range(B)) and rho[0] == 0
    assert all(j % B in A for j in (0, 1, -1, -2))
    for h in good:
        assert dx(rho, h) == B**2//3 and overlap(h) > 0
        assert all((j+h) % B not in A for j in (0, 1, -1, -2))


class Runs:
    def __init__(self, z, counts=None, changes=None):
        self.n = n = N+b*J+z
        self.z = z
        self.rows = [[] for _ in range(b)]
        self.images = []
        self.middle = defaultdict(list)
        if counts is None:
            counts = {}
        self.p = P if counts else 0
        v = 0
        for (h, hp), (r, rp) in counts.items():
            inc, amount = changes[h]
            assert -l <= inc <= l and 0 <= amount <= l*l
            # Active and neutral labels in the adjustable interval.
            d, rem = divmod(amount, l)
            self.middle[h].append((v+d, l-rem))
            self.middle[h].append((v+d+l-rem+1, rem))
            self.middle[0].append((v, d))
            if rem:
                self.middle[0].append((v+d+l-rem, 1))
            self.middle[0].append((v+d+l+int(bool(rem)), l-d-int(bool(rem))))
            v += 2*l
            # Exchange sites of the two active residues with neutral sites.
            for i, start, length in ((h, r-l, r-l+inc), (hp, rp, rp+inc)):
                assert 0 <= length <= start+l
                self.middle[i].append((v, length))
                self.middle[0].append((v+length, start+l-length))
                v += start+l
        self.T = v
        low = b*J+z-v-self.p-3
        used_low = 0
        for i in range(b):
            # All labels here are already in the final rank order.
            bottom = 2*K*rho[i % B] + (0 if i < B else K)
            first = bottom+low+v*int(bottom >= K)+self.p*int(bottom >= Y)
            self.add(i, K, first if i < B else first+K-1, 1 if i < B else -1)
            if i == 0:
                self.add(i, 1, n-3)
                self.add(i, self.p, Y+low+v)
            for first, length in self.middle[i]:
                self.add(i, length, K+low+first)
            after = [n-3+j for j in (1, 2) if (z-3+j) % b == i]
            length = K+J+int(i < z)-self.rows[i][-1][1]-len(after)
            self.add(i, length, used_low)
            used_low += length
            for a in after:
                self.add(i, 1, a)
            assert self.rows[i][-1][1] == K+J+int(i < z)
        assert used_low == low
        end = 0
        for a, size in sorted(self.images):
            assert a == end
            end += size
        assert end == n

    def add(self, i, length, first, step=1):
        assert length >= 0 and abs(step) == 1
        if length:
            start = self.rows[i][-1][1] if self.rows[i] else 0
            self.rows[i].append((start, start+length, first-start*step, step))
            self.images.append((min(first, first+(length-1)*step), length))

    def distance(self, s):
        ans = edges = 0
        for i, row in enumerate(self.rows):
            for offset in (s, s-self.n):
                v, j = divmod(i+offset, b)
                for left, right, c, d in row:
                    for x, y, a, w in self.rows[j]:
                        lo, hi = max(left, x-v), min(right, y-v)
                        if lo >= hi:
                            continue
                        # On these shifts the two runs have disjoint rank ranges.
                        f = lambda t: c+d*t - (a+w*(t+v))
                        assert f(lo)*f(hi-1) > 0
                        ans += abs(f(lo)+f(hi-1))*(hi-lo)
                        edges += hi-lo
        assert edges == self.n and ans % 2 == 0
        return ans//2


def example(z):
    n = N+b*J+z
    reference = Runs(z)
    target = 2*((n*(n+1)+3)//6)
    counts = {}
    changes = {}
    for h in range(b):
        hp = (z-h) % b
        if h >= hp or h % B not in good or hp % B not in good:
            continue
        s = (J+2)*b+h
        U, rem = divmod(reference.distance(s+b)-reference.distance(s), 2)
        assert rem == 0
        counts[h, hp] = (2*P*overlap(hp)-U, 2*P*overlap(h))
        changes[h] = (0, l*l//2)
    assert counts
    for h, hp in counts:
        s = (J+2)*b+h
        def score(inc):
            changes[h] = (inc, l*l//2)
            return Runs(z, counts, changes).distance(s)-target
        # The exchanged sites have successive middle labels in their own
        # residue, so the gain is constant. Check this by direct evaluation.
        start = score(0)
        step = score(1)-start
        assert step > 0 and score(-l) == start-l*step < 0
        assert score(l) == start+l*step > 0
        lo = (-start)//step
        error = score(lo)
        assert error == start+lo*step
        assert -4*K <= error <= 0 and error % 2 == 0
        changes[h] = (lo, l*l//2-error//2)
    result = Runs(z, counts, changes)
    checked = 0
    for pair in counts:
        for h in pair:
            for Q in (J+2, J+3, K//3, K//2, K-4, K-3):
                s = b*Q+h
                assert result.distance(s) == target
                assert result.distance(n-s) == target
                checked += 2
    return n, len(counts), checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    validate()
    for residue in (7, 19, 24):
        print("order, pairs, checks", *example(residue), flush=True)
    # This second test template has at least one pair in every remainder.
    rho = (0, 8, 37, 30, 15, 11, 35, 1, 23, 10, 29, 14, 13, 9, 18, 21, 26, 41,
           5, 2, 12, 34, 38, 6, 33, 19, 40, 24, 25, 39, 20, 22, 32, 4, 28, 16,
           31, 36, 27, 17, 3, 7)
    B, b, y = 42, 84, 9
    good = set()
    for j in (4, 5, 11, 12, 14, 15, 16):
        good.update((j, (-j) % B))
    A = {i for i in range(B) if rho[i] < y}
    N, J, Y = b*K, 100*b*b*P, 2*K*y
    validate()
    records = [example(i) for i in range(b)]
    assert min(c for _, c, _ in records) > 0
    print("all remainders, pairs, checks", b, sum(c for _, c, _ in records),
          sum(t for _, _, t in records))
