"""Boundary inequality on 1 <= x <= 2. Python 3.10+, no external packages."""
from functools import cache
from itertools import permutations
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("assertions are required")
root = Path(__file__).resolve().parent
prior = runpy.run_path(str(root/'sparse-upper.py'))
pairs = prior['PAIR_MASKS']
small = prior['SMALL_MAXIMA']
assert pairs == (3, 5, 9, 6, 10, 12)
assert small == (1, 1, 2, 3, 10, 16, 48)
triples = (7, 11, 13, 14)
six = [tuple(map(int, line.split())) for line in (root/'six-exact.txt').read_text().splitlines()]
assert len(six) == 10 and all(len(row) == 16 and row[:8] == row[8:] for row in six)


def check_six():
    """Compare the independent unpruned table with the stored dominating rows."""
    source = (root/'six-links.txt').read_text().splitlines()
    assert source[:2] == ['nodes 67296777', 'largest mass 48 largest triple count 5']
    raw = [tuple(map(int, line.split())) for line in source[2:]]
    assert len(raw) == len(set(raw)) == 8
    assert all(len(r) == 4 and 0 <= r[0] <= r[1] <= r[2] for r in raw)
    expanded = {(*p, h) for i, j, k, h in raw for p in permutations((i,j,k))}
    maximal = {v for v in expanded
               if not any(w != v and all(a <= b for a,b in zip(v,w)) for w in expanded)}
    assert maximal == {(r[3]-1, r[5]-1, r[6]-1, r[7]) for r in six}


@cache
def sub(mask):
    return tuple(x for x in range(mask+1) if x & ~mask == 0)


@cache
def triple_cap(v):
    """An outward ideal on two units has either empty or nonempty support."""
    return max(r[7] for r in six if all(1+a <= r[i] for a, i in zip(v, (3, 5, 6))))


def envelopes():
    # Ignore cost and remaining edges. Deduplicate only on retained data.
    seen = set()
    for _, v, ideals, causes, _ in prior['cases']():
        key = (v, tuple(sorted(ideals)), tuple(causes))
        if key in seen:
            continue
        seen.add(key)
        values = [1, 2, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 268]
        for i, a in zip(pairs, v):
            values[i] = 4+a
        group = []
        for t in triples:
            local = tuple(a for m, a in zip(pairs, v) if m & ~t == 0)
            base = 7 + sum(local)
            cap = triple_cap(local)
            possible = sum(1 << m for m, u in enumerate(causes) if u & ~t == 0)
            options = []
            for actors in sub(possible):
                required = 0
                for m, u in enumerate(causes):
                    if actors >> m & 1:
                        required |= u
                if actors and (required != t or actors.bit_count() < 2):
                    continue
                full = sum(small[(live & actors).bit_count()] for live, u in ideals if u & ~t == 0)
                options.append((actors, min(48, base+min(full, cap))))
            group.append(options)

        def visit(depth, occupied):
            if depth == 4:
                yield tuple(values)
                return
            for actors, upper in group[depth]:
                if actors & occupied == 0:
                    values[triples[depth]] = upper
                    yield from visit(depth+1, occupied | actors)
        yield from visit(0, 0)
    print("prefix states", len(seen))


def frontier():
    rows = set(envelopes())
    # Proper singleton and pair coordinates are exact, triples are upper bounds.
    for r in rows:
        assert all(0 <= r[i]-4 <= 6 for i in pairs)
        if sum(r[i] == 10 for i in pairs) == 2:
            assert all(r[i] == 20 for i in triples)
            assert all(r[i] == r[15^i] for i in pairs)
    relabel = [tuple(sum(1 << p[i] for i in range(4) if t >> i & 1) for t in range(16))
               for p in permutations(range(4))]
    labeled = {tuple(r[i] for i in order) for order in relabel for r in rows}
    keep = []
    for r in sorted(labeled, key=lambda x: (-sum(x), x)):
        if not any(all(x <= y for x, y in zip(r, s)) for s in keep):
            keep.append(r)
    reps = sorted(r for r in keep if r == min(tuple(r[i] for i in p) for p in relabel))
    print("labeled envelopes", len(labeled), "maximal", len(keep), "orbits", len(reps))
    return reps


# Exact integer polynomials, low degree first.
class Poly(tuple):
    def __add__(self, other):
        if isinstance(other, int):
            return Poly((self[0]+other, *self[1:]))
        if len(other) > len(self):
            return other+self
        return Poly(tuple(x+y for x,y in zip(self, other)) + self[len(other):])

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, int):
            return Poly(x*other for x in self)
        a = [0]*(len(self)+len(other)-1)
        for i, x in enumerate(self):
            if x:
                for j, y in enumerate(other):
                    a[i+j] += x*y
        return Poly(a)

    __rmul__ = __mul__

    @cache
    def __pow__(self, n):
        return Poly((1,)) if n == 0 else self * self**(n-1)

    def __sub__(self, other):
        return self + (-1)*other


@cache
def positive(poly):
    # Multiply p((1+2z)/(1+z)) by (1+z)^d. Nonnegative coefficients
    # suffice for 1 <= x < 2 and the leading coefficient checks x = 2.
    d = len(poly)-1
    row = Poly((0,))
    for i, a in enumerate(poly):
        row += a * Poly((1,2))**i * Poly((1,1))**(d-i)
    assert min(row) >= 0, (poly, row)
    return not any(row)


x = Poly((0, 1))
d = 1+x
q = d**2 - 2
a4 = 3*d**2 - 2
b = 3*a4**2 - 2*d**4
c = 3*b**2 - 2*a4**4
assert b == (1, 28, 114, 100, 25)
positive(25*c - 68*b**2)
# N_j and N_j times N_4 versus K^(j/4) and K^(1+j/4).
limits = (100, 111, 138, 190, 294)
for j in (1, 2, 3):
    assert limits[j]**4 * 25**j <= 100**4 * 68**j
    assert (limits[j]*limits[4])**4 * 25**(4+j) <= 100**8 * 68**(4+j)
assert 270*25 <= 68*100
den = 4*b


def polynomial_values(r):
    canonical = sum(r[i] == 10 for i in pairs) == 2
    h = [Poly((1,))] + [d]*14 + [b]
    for i in pairs:
        v = r[i]-4
        h[i] = d**2 + (v-v//3)*x + (v//3)*x**2
    for i in triples:
        h[i] = d*a4 if canonical else d**3 + (r[i]-8)*x**2
    return h


def bounds(r):
    h = polynomial_values(r)
    # Four parallel edges, after bounding each opposite pair of
    # two-element terms by the mean of their squares.
    scalar = (q**4 + 8*q**3*d**2 + 12*q**2*d**4 + 2*b**2
              + 2*(q+d**2)*sum(h[t]**2 for t in triples)
              + sum(2*(q**2+2*q*d**2)*h[t]**2 + h[t]**4 for t in pairs))
    equal = positive(c-scalar)
    # The entry indexed by T is g[T] / (2 sqrt(b))^|T|.
    g = [sum((2**u.bit_count())*q**((t^u).bit_count())*h[u]**2 for u in sub(t))
         for t in range(16)]
    for mask in range(1,16):
        rank = mask.bit_count()
        norm = sum(g[t]**2 * den**((mask^t).bit_count()) for t in sub(mask))
        limit = limits[rank]
        positive(limit*den**rank - 100*norm)
        # Flipping the flattening gives the same squared Gram norm.
        if mask >= (15^mask):
            continue
        gram = Poly((0,))
        for i in sub(mask):
            for j in sub(mask):
                t = 2*rank - i.bit_count() - j.bit_count()
                inner = sum(g[i|u]*g[j|u]*den**(((15^mask)^u).bit_count())
                            for u in sub(15^mask))
                gram += inner**2 * den**t
        positive(729*den**8 - 100*gram)
    return equal


def main():
    check_six()
    reps = frontier()
    print("pairs in order", pairs, "triples in order", triples)
    count = 0
    for r in reps:
        eq = bounds(r)
        count += int(eq)
        print(*(r[i] for i in pairs+triples), "equality" if eq else "bounded")
    assert count == 1
    print("verified on [1,2]", len(reps), "scalar,", 15*len(reps), "vertex,",
          7*len(reps), "Gram bounds")


if __name__ == '__main__':
    main()
