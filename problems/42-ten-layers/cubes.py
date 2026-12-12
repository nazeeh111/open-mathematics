"""Count fourth-layer image sizes above a pair of Boolean cubes.

Counts for three successive widths share one enumeration. The last width
has two extra inputs U <= V. For the middle width set V to a fixed bit,
so its pair simply marks the idle wire. For the smallest width use only
matchings with U paired to V, and discard that pair.
"""
from collections import Counter, defaultdict
from itertools import permutations
from math import prod
from projections import matchings, require
from suffix import outputs
from transfer import cube, network, orbit


def arrays(k):
    """All binary arrays monotone along each direction of a k-cube."""
    n = 1 << k
    return [tuple(i for i in range(n) if x >> i & 1)
            for x in range(1 << n)
            if all(x >> (i | (1 << j)) & 1 for i in range(n)
                   if x >> i & 1 for j in range(k))]


def shapes(k, pins):
    """Local matchings with 'pins' ordered endpoints attached to outer wires.

    Count labeled copies grouped by coordinate permutation of this cube.
    Each key keeps the pins and internal pairs. All other vertices are
    available to the bijection joining the two cubes.
    """
    n = 1 << k
    group = [tuple(sum(((i >> j) & 1) << p[j] for j in range(k)) for i in range(n))
             for p in permutations(range(k))]
    by_size = defaultdict(Counter)
    for row in matchings(range(n)):
        unused = sorted(set(range(n)) - set(sum(row, ())))
        for outer in permutations(unused, pins):
            key = min((tuple(p[i] for i in outer),
                       tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in row)))
                      for p in group)
            by_size[len(unused)-pins][key] += 1
    return by_size


def codes(k, words, pattern, outer, local_start, reorder):
    """Give the endpoints of each pair the same ternary place value."""
    pins, pairs = pattern
    weights = [0]*(1 << k)
    for i, digit in zip(pins, outer):
        weights[i] = 3**digit
    for digit, (a, b) in enumerate(pairs, local_start):
        weights[a] = weights[b] = 3**digit
    free = [i for i, v in enumerate(weights) if not v]
    require(len(free) == len(reorder), "bad cross matching")
    for i, digit in zip(free, reorder):
        weights[i] = 3**digit
    return {sum(weights[i] for i in x) for x in words}


def counts(k):
    n = 1 << k
    words = arrays(k)
    patterns = [shapes(k, p) for p in range(3)]
    counts0, counts1, counts2 = Counter(), Counter(), Counter()
    # Last digits n-1 and n are reserved for contacts with U,V. When
    # paired together they use only digit n. Exchanging the two complete
    # cubes doubles the count for each of the two split cases.
    for left, right, factor in (((), (), 1), ((n-1, n), (), 2), ((n-1,), (n,), 2)):
        L, R = patterns[len(left)], patterns[len(right)]
        for size in sorted(L.keys() & R.keys()):
            # Low digits record the cross pairs. All left contributions
            # can be tabulated independently of the cross bijection.
            masks = []
            for pattern, many in L[size].items():
                first = codes(k, words, pattern, left, size, range(size))
                masks.append((sum(1 << i for i in first), many))
            start = size + (n-size-len(left))//2
            for pattern, many in R[size].items():
                for order in permutations(range(size)):
                    second = codes(k, words, pattern, right, start, order)
                    for mask, copies in masks:
                        both = 0
                        for offset in second:
                            both |= mask << offset
                        multiplicity = factor * many * copies
                        if not left:
                            # The free outer pair contributes 1, 2 or 3
                            # independent possibilities, respectively.
                            c = both.bit_count()
                            counts0[c] += multiplicity
                            counts1[2*c] += multiplicity
                            counts2[3*c] += multiplicity
                        else:
                            u, v = 3**(n-1), 3**n
                            two = both | (both << u)
                            three = both | (two << v)
                            counts1[two.bit_count()] += multiplicity
                            counts2[three.bit_count()] += multiplicity
    return counts0, counts1, counts2


def perfect(vertices):
    if not vertices:
        yield ()
        return
    a = vertices[0]
    for j, b in enumerate(vertices[1:], 1):
        for rest in perfect(vertices[1:j]+vertices[j+1:]):
            yield ((a, b),)+rest


def brute(k):
    """Small independent control. Sort each pair on each input directly."""
    n = 1 << k
    words = [sum(1 << bit for bit in w) for w in arrays(k)]
    result = []
    for h in range(3):
        extra = ((0,), (0, 1), (0, 2, 3))[h]
        inputs = {x | (y << n) | (z << (2*n)) for x in words for y in words for z in extra}
        sizes = Counter()
        for row in perfect(tuple(range(2*n+(2 if h else 0)))):
            out = set()
            for x in inputs:
                for i, j in row:
                    if x >> i & 1 and not x >> j & 1:
                        x ^= (1 << i) | (1 << j)
                out.add(x)
            sizes[len(out)] += 1
        result.append(sizes)
    return tuple(result)


def frontier():
    """Check the two smallest image sizes, including deletions of gates."""
    first = network("B4", 18, 4)
    other = network("G506", 18, 4)
    require(first[:3] == other[:3], "different openings")
    for p, size, many, least, witness in (
        (first, 504, 6, 561, "cube18"), (other, 506, 36, 509, "second18")
    ):
        q = network(witness, 18, 11)
        require(q[:3] == p[:3] and set(q[3]) == set(p[3]), "wrong upper witness")
        require(len(p[3]) == (8 if size == 504 else 9), "matching size")
        require(len(outputs(18, p)) == size and len(orbit(p[3])) == many,
                "unaccounted orbit")
        drops = [p[3][:j]+p[3][j+1:] for j in range(len(p[3]))]
        require(min(len(outputs(18, p[:3]+(drop,))) for drop in drops) == least,
                "single deletion size")
    print("Fourth matchings through 508 words agree with the two certified openings")


def main():
    for k in (1, 2):
        require(counts(k) == brute(k), f"mismatched cube histogram at dimension {k}")
    print("Cube counts agree with all labeled matchings and direct simulation at widths 4-6, 8-10",
          flush=True)
    ref = cube() + (tuple((i, i+8) for i in range(8)),)
    require(len(orbit(ref[3])) == 6, "number of aligned cube matchings")
    for h, data in enumerate(counts(3)):
        total = sum(data.values())
        require(total == prod(range(1, 16+(2 if h else 0), 2)), "incomplete matching count")
        minimum = min(data)
        require((minimum, data[minimum]) == (168*(h+1), 6), "unexpected minimum")
        q = network("cube" + str(16+h), 16+h, 9+h)
        start = ref if h < 2 else (ref[0]+((16, 17),),) + ref[1:]
        require(q[:4] == start, "wrong opening on a cube witness")
        require(len(outputs(16+h, start)) == minimum, "witness misses minimum")
        if h == 2:
            require(sorted(data)[2] == 509, "unexpected intermediate size")
        require(sorted(data.items())[1] == [(190, 27), (350, 36), (506, 36)][h], "second size")
        print(f"{16+h} wires: {total} maximum matchings, {data[minimum]} minimize at {minimum}")
        print("First image sizes and counts:", sorted(data.items())[:4], flush=True)
    frontier()
    alt = network("C488", 18, 4)
    require(len(outputs(18, alt)) == 488, "other opening")
    q = network("alternate18", 18, 11)
    require(all(set(a) == set(b) for a, b in zip(alt, q)), "alternative prefix")


if __name__ == "__main__":
    main()
