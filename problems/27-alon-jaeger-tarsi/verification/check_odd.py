"""Odd-dimensional equality in Appendix F, including arbitrary affine offsets.

All matrix tests are on actual inputs. In dimension three a change of variables
normalizes the input target, and all 125 output targets and 155 affine planes
are tested for each full-rank representative supplied by check_four.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, factorial

from check_four import matrices, full, unit, weight

F = range(5)
G = range(1, 5)
B = ((1, 1), (1, 4))
T = ((1, 1, 0), (1, 4, 0), (1, 0, 1))
K = ((1, 1, 0), (0, 1, 1), (1, 1, 1))
PAIR = {8: 1, 10: 16, 11: 8}
SINGLE = {12: 20, 13: 16, 16: 4}
CROSS = {24: 1, 26: 4, 30: 16, 32: 36, 33: 32, 34: 4, 35: 8, 36: 24}
PATH = {24: 1, 30: 24, 32: 48, 34: 16, 35: 24, 36: 12}


def dot(a, b):
    return sum(x*y for x,y in zip(a,b,strict=True)) % 5


def image(A, x):
    return tuple(dot(row, x) for row in A)


def counts(n):
    """Numbers of distinct matrices of the three types at ordinary equality."""
    m = n//2
    def paired(k):
        return factorial(2*k)**2 * 48**k // factorial(k)
    s = 4*n*n*paired(m)
    return s, 16*m*s, 18*4**5*comb(n,3)**2*paired(m-1) if m else 0


def ordinary_type(A, c):
    # A column with one entry identifies the scalar, if present.
    supports = [tuple(i for i in range(3) if row[i]) for row in A]
    for j, col in enumerate(zip(*A)):
        if weight(col) != 1:
            continue
        i, = [k for k in range(3) if col[k]]
        pair = tuple(k for k in range(3) if k != j)
        rows = [k for k in range(3) if k != i]
        if any(supports[k] != pair or c[k] for k in rows):
            continue
        u = tuple(A[i][k] for k in pair)
        if not any(u):
            return 1 if c[i] else 0
        if not c[i] and (weight(u) == 1 or unit(u) in {
                unit(tuple(A[h][k] for k in pair)) for h in rows}):
            return 2
    # For K the two zeros are in different rows and columns. A single
    # full row and column determine the scaling of every other entry.
    if any(c) or sorted(map(weight,A)) != [2,2,3] or sorted(map(weight,zip(*A))) != [2,2,3]:
        return 0
    i, = [i for i, row in enumerate(A) if all(row)]
    j, = [j for j, col in enumerate(zip(*A)) if all(col)]
    if all((A[r][k]*A[i][j]-A[r][j]*A[i][k])%5 == 0
           for r,k in product(range(3), repeat=2) if A[r][k]):
        return 3
    return 0


def predicted_cuts(A, c):
    result = set()
    for p in combinations(range(3), 2):
        inside = [i for i, row in enumerate(A) if
                  tuple(j for j, x in enumerate(row) if x) == p]
        if len(inside) != 2 or any(c[i] for i in inside):
            continue
        last, = set(range(3)) - set(inside)
        rows = [tuple(row[j] for j in p) for row in A]
        missing = {(1,x) for x in G} - {unit(rows[i]) for i in inside}
        for deleted in missing:
            kept, = missing - {deleted}
            vanishes = not any(rows[last]) or unit(rows[last]) == kept
            if bool(c[last]) == vanishes:
                v = tuple(deleted[p.index(j)] if j in p else 0 for j in range(3))
                result.add((v,0))
    return result


def exhaust_three():
    grid = list(product(G,repeat=3))
    normals = [v for v in product(F,repeat=3) if any(v) and unit(v)==v]
    planes = {}
    for v in normals:
        rows = [0]*5
        for i,x in enumerate(grid):
            rows[dot(v,x)] |= 1 << i
        for t in F:
            planes[v,t] = rows[t]
    assert len(planes) == 155
    mass = reps = cases = 0
    types = Counter()
    targets = Counter()
    frequencies = Counter()
    count13 = 0
    for A, mult in matrices(3,normals):
        mass += mult
        reps += 1
        hist = Counter()
        kind = set()
        for c in product(F,repeat=3):
            bits = (1<<64)-1
            for row, value in zip(A,c,strict=True):
                bits &= ~planes[row,value]
            ordinary = bits.bit_count()
            hist[ordinary] += 1
            k = ordinary_type(A,c)
            assert ordinary >= 24 and (ordinary==24)==bool(k)
            if k:
                kind.add(k)
                targets[k] += mult
            sharp = set()
            for h,mask in planes.items():
                left = (bits & ~mask).bit_count()
                assert left >= 12
                if left == 12:
                    sharp.add(h)
                elif left == 13:
                    count13 += mult
            cases += len(planes)
            assert sharp == predicted_cuts(A,c), (A,c,sharp)
            if sharp:
                frequencies[ordinary] += mult*len(sharp)
        assert len(kind) <= 1
        if kind:
            k, = kind
            types[k] += mult
            if k in (2,3):
                assert hist == (CROSS if k==2 else PATH)
    assert (mass,reps,cases) == (1488000,112,2170000)
    assert tuple(types[i] for i in (1,2,3)) == counts(3)
    assert targets == {1:27648,2:110592,3:18432}
    assert frequencies == {24:276480,25:221184,28:55296}
    assert count13 == 1105920
    print("At 13 after deletion, triples for fixed a", count13)
    print("Dimension three, matrices, representatives, normalized cut tests", mass,reps,cases)
    print("Ordinary classes", sorted(types.items()), "with targets", sorted(targets.items()))
    print("Post-deletion triples by ordinary count",sorted(frequencies.items()))


def multiply(first, second):
    result = Counter()
    for x,a in first.items():
        for y,b in second.items():
            result[x*y] += a*b
    return result


def totals():
    assert counts(1) == (4,0,0) and 4*4*3==48
    for n in (3,5,7):
        r = n-2
        s,t,j = counts(r)
        dist = Counter()
        for size, number, table in [(1,s,SINGLE),(3,t,CROSS),(3,j,PATH)]:
            if not number:
                continue
            add = 1 if size==1 else 4
            row = Counter({add*l:f for l,f in table.items()})
            for _ in range((r-size)//2):
                row = multiply(row,PAIR)
            assert sum(row.values()) == 5**r*(8 if size==1 else 1)
            for l,f in row.items():
                dist[l+12*8**((n-3)//2)] += f*number*384*comb(n,2)**2
        assert sum(dist.values()) == 384*comb(n,2)**2*5**r*(8*s+t+j)
        a,b,c = counts(n)
        # Each full pair block gives two optimal deletions, including
        # the linked pair in case 2. There is no such plane within K.
        assert dist[3*8**(n//2)] == (4*a+b)*(n-1)+c*(n-3)
        print("n",n,"matrices",a+b+c,"with targets",4*a+b+c,
              "triples",sum(dist.values()),"possible starting counts",len(dist))


def check_examples():
    # Construct shifted blocks over the original field and compare both counts.
    # The last block is the exceptional one. A row may use either input of the
    # first pair. Its value on the surviving line vanishes except in case 1.
    total = 0
    for n in (3,5,7):
        for end in [((2,),),T,K]:
            if len(end)>n-2:
                continue
            blocks = [B]*((n-len(end))//2)+[end]
            for mode in range(3):
                A, c, pos = [], [0]*n, 0
                for block in blocks:
                    for row in block:
                        v = [0]*n
                        v[pos:pos+len(row)] = row
                        if pos and mode:
                            j = (len(A)+mode)%5
                            v[:2] = [2*j%5,j]
                        if len(row)==1:
                            if mode==2:
                                v[:2] = [3,1]
                            else:
                                c[-1] = 1
                        A.append(tuple(v))
                    pos += len(block)
                assert full(A)
                a = tuple((i+2)%5 for i in range(n))
                b = tuple((u+v)%5 for u,v in zip(image(A,a),c,strict=True))
                before = after = 0
                for x in product(*(tuple(t for t in F if t!=s) for s in a)):
                    if all(dot(row,x)!=k for row,k in zip(A,b,strict=True)):
                        before += 1
                        after += (x[1]-a[1]-2*(x[0]-a[0]))%5 != 0
                assert after == 12*8**((n-3)//2)
                # Count on the deleted line by independent small blocks.
                predicted = 0
                for t in G:
                    pos = 2
                    ways = 1
                    for block in blocks[1:]:
                        residual = tuple((c[i]-t*(A[i][0]+2*A[i][1]))%5
                                         for i in range(pos,pos+len(block)))
                        choices = sum(all(x!=y for x,y in zip(image(block,z),residual,strict=True))
                                      for z in product(G,repeat=len(block)))
                        ways *= choices
                        pos += len(block)
                    predicted += ways
                assert before == predicted+after
                total += 1
    print("Odd shifted examples checked on actual inputs",total)


def strict_five():
    losses = [4**(z+(11-z)%2) for z in range(8)]
    slacks = [4+60*comb(z,2)+1032*comb(z,4)-x for z,x in enumerate(losses)]
    assert min(slacks) == 0
    main = sum(c*comb(11,i)*(5**(6-i)-1)//4 for i,c in ((0,4),(2,60),(4,1032)))
    assert 4**11-main == 1620520 > 103*5**6
    print("Rank five, eleven labels, slacks",slacks)


if __name__ == "__main__":
    strict_five()
    exhaust_three()
    totals()
    check_examples()
