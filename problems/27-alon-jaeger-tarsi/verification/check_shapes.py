"""Extremal products, split inequalities and hyperplanes over the five-element field."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial, prod

F = range(5)
G = range(1, 5)
N = [1, 3, 8, 24, 64, 192, 512, 1536, 4096]
R = [None, 2, 4, 12, 32, 96, 256, 768, 2048]


def strictness():
    assert 32 + 11*48 == 560 > N[6]
    inside = [0, 0, 12, 36, 96, 288, 768]
    products = [inside[s]*N[7-s] for s in range(2,7)]
    assert products == [2304]*5
    assert min(2*1024+2*192, 2530) > 2304
    print("Thirteen labels in rank seven", products, "other cases", 2432, 2530)
    cases = [2304*2, 11*384+256, 24*128+16*96, 56*48+64*32,
             304*16, 925*6-2*256, (2*10*768+3*2048)//5,
             (2*10*768-8*256)//3, 5002]
    assert min(cases) > N[8]
    print("Sixteen labels, strict branches except twelve inside", cases)
    for n in (4, 6, 8):
        for s in range(1,n):
            assert (N[s]*N[n-s] == N[n]) == (s % 2 == 0)
            assert N[s]*N[n-s] >= N[n]
            for value in (R[s]*N[n-s], N[s]*R[n-s]):
                assert (value == R[n]) == (s % 2 == 0)
                assert value >= R[n]
    for n in (4, 6):
        counts = [12, 40, 120, 304][:n-2]
        strict = [(t-4**(s-2))*R[n-s+1]//4
                  for s,t in enumerate(counts[:-1], 2)] + [counts[-1]]
        if n == 6:
            strict.append(425)
        assert min(strict) > R[n] == 4*N[n-2]
        print("After deletion", n, "strict branches except pair equalities", strict)
    for k in (4, 5):
        types = Counter()
        for values in product(F,repeat=k):
            pairs = sum(x == y for x,y in combinations(values,2))
            repeats = k-len(set(values))
            assert k*repeats >= 2*pairs
            if k*repeats == 2*pairs:
                types[len(set(values))] += 1
        assert types == {1: 5, k: prod(5-j for j in range(k))}
        print("Equality in the repetition bound", k, "values", sorted(types.items()))


def planes():
    """Every invertible plane map, adjusted offset and normal, with no orbit reductions."""
    blocks = 0
    classified = Counter()
    reference = None
    for a,b,c,d in product(F,repeat=4):
        if (a*d-b*c) % 5 == 0:
            continue
        full = all([a,b,c,d])
        targets = Counter()
        for u,v in product(F,repeat=2):
            points = [(x,y) for x,y in product(G,repeat=2)
                      if (a*x+b*y)%5 != u and (c*x+d*y)%5 != v]
            classified[len(points)] += 1
            if full:
                # A nonzero adjusted target is on a coordinate axis or
                # a column line precisely when one of these four tests vanishes.
                special = (u*v*(a*v-c*u)*(b*v-d*u))%5 == 0
                expected = 8 if not (u or v) else (10 if special else 11)
                assert len(points) == expected
                targets[expected] += 1
            assert (len(points) == 8) == (full and (u,v) == (0,0))
            if len(points) != 8:
                continue
            blocks += 1
            hist = Counter()
            for i,j in product(F,repeat=2):
                values = [(i*x+j*y)%5 for x,y in points]
                hist[tuple(values.count(t) for t in F)] += 1
            assert hist == {(8,0,0,0,0):1,(4,1,1,1,1):8,(0,2,2,2,2):16}
            reference = hist
        if full:
            assert targets == {8:1, 10:16, 11:8}
    assert sum(classified.values()) == 480*25 and blocks == 192
    print("All adjusted targets in the plane", sorted(classified.items()))
    return reference


def partitions(indices):
    if not indices:
        yield ()
    else:
        x, *tail = indices
        for y in tail:
            for rest in partitions([z for z in tail if z != y]):
                yield ((x,y),)+rest


def add_counts(left,right):
    """Multiplicity of each scalar sum on a product of independent witnesses."""
    return tuple(sum(left[i]*right[(j-i)%5] for i in F) for j in F)


def blocks(hist):
    for m in range(1,5):
        n = 2*m
        pairings = tuple(partitions(list(range(n))))
        assert len(pairings) == factorial(n)//(2**m*factorial(m))
        # A row support is encoded by its bit mask of columns. Repeated masks
        # recover the two rows in the same block.
        patterns = set()
        for rows in pairings:
            for pairs in pairings:
                for cols in permutations(pairs):
                    masks = [0]*n
                    for (i,j),(u,v) in zip(rows,cols,strict=True):
                        masks[i] = masks[j] = (1 << u) + (1 << v)
                    patterns.add(tuple(masks))
        matrices = len(patterns) * 192**m
        assert matrices == factorial(n)**2 * 192**m // (4**m * factorial(m))
        # For one extremal matrix and fixed compatible offsets, all
        # nonzero normals and all five adjusted intercepts.
        normals = sharp = 0
        for types in product(hist,repeat=m):
            active = [t for t in types if t[0] != 8]
            if not active:
                continue
            multiplicity = prod(hist[t] for t in types)
            normals += multiplicity
            counts = (1,0,0,0,0)
            for t in types:
                counts = add_counts(counts,t)
            assert sum(counts) == N[n] and max(counts) <= N[n]-R[n]
            for value, count in enumerate(counts):
                equality = N[n]-count == R[n]
                assert equality == (len(active)==1 and active[0][0]==4 and value==0)
                if equality:
                    sharp += multiplicity
        assert normals == 5**n-1 and sharp == 4*n
        print("n",n,"support patterns",len(patterns),"matrices",matrices,
              "normals",normals,"sharp hyperplanes",sharp//4)

        spectrum = Counter()
        choices = {8:1, 10:16, 11:8}
        for row in product(choices, repeat=m-1):
            value = R[n]+4*prod(row)
            spectrum[value] += n*matrices*prod(choices[t] for t in row)
        assert spectrum[N[n]] == n*matrices
        assert sum(spectrum.values()) == n*matrices*5**(n-2)
        assert len(spectrum) == m*(m+1)//2
        # Each ordinary matrix gives n cuts. Every other matrix gives one.
        distinct = sum(spectrum.values())-(n-1)*matrices
        assert distinct == matrices*(1+n*(5**(n-2)-1))
        print("Matrices minimizing after deletion", distinct, "pairs", sum(spectrum.values()))
        print("Pairs by ordinary count", sorted(spectrum.items()))


def examples():
    """Directly evaluate coupled invertible matrices at nonzero input offsets."""
    for n in (4, 6, 8):
        for c,d in [(0,0),(1,0),(1,2)]:
            def image(x):
                y = []
                for i in range(0,n,2):
                    z = 2*x[0]+x[1] if i == 2 else 0
                    y.extend([(x[i]+x[i+1]+c*z)%5, (x[i]-x[i+1]+d*z)%5])
                return y
            a = [i%4+1 for i in range(n)]
            b = image(a)
            before = after = 0
            for x in product(*(tuple(t for t in F if t != a_i) for a_i in a)):
                if all(u != v for u,v in zip(image(x), b, strict=True)):
                    before += 1
                    after += (x[1]-a[1]-2*(x[0]-a[0]))%5 != 0
            expected = {(0,0):64, (1,0):72, (1,2):76}[c,d]
            assert before == expected*8**(n//2-2) and after == R[n]
            print("Coupling", (c,d), "n", n, "before", before, "after", after)


if __name__ == "__main__":
    strictness()
    blocks(planes())
    examples()
