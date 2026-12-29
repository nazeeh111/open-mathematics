"""Physical checks for the interleaving stage of the width proof.

The check reconstructs the actual tile runs around every swap in literal
column coordinates. It uses no column transitions from the proof verifier.
"""

from itertools import combinations, product


def interleavings(m, count):
    for ind in combinations(range(m), count):
        seq = []
        counts = [0, 0]
        for i in range(m):
            kind = int(i in ind)
            seq.append((kind, counts[kind]))
            counts[kind] += 1
        yield tuple(seq)


def swap_layout(first, last, a, b):
    p = a * b
    n = len(first)

    def shape(z):
        i, j = z
        return (a, b, j % a) if i else (b, a, j % b)

    start = {}
    y = 0
    for z in first:
        w, h, r = shape(z)
        start[z] = (r - w if r else 0, y)
        y += h
    height = y
    order = {z: i for i, z in enumerate(last)}
    positions = list(first)
    rectangles = []
    cuts = []
    for level in range(n):
        swaps = [
            i for i in range(n - 1) if order[positions[i]] > order[positions[i + 1]]
        ]
        if not swaps:
            break
        assert not set(swaps).intersection(j + 1 for j in swaps)
        for i in swaps:
            u, v = positions[i : i + 2]
            w, h, r = shape(u)
            w2, h2, r2 = shape(v)
            x, y = start[u]
            l, t = start[v]
            assert y + h == t and w != w2
            cut = next(
                k
                for k in range(level * p + 1, (level + 1) * p + 1)
                if k % w == r and k % w2 == r2
            )
            assert (cut - x) % w == (cut - l) % w2 == 0 and max(x, l) < cut
            rectangles.extend(((x, y, cut, y + h), (l, t, cut, t + h2)))
            start[v] = (cut, y)
            start[u] = (cut, y + h2)
            cuts.append(cut)
            positions[i], positions[i + 1] = v, u
    assert tuple(positions) == last
    right = n * p + 1
    expected_y = 0
    for z in last:
        x, y = start[z]
        w, h, r = shape(z)
        assert y == expected_y and x % w == r
        end = right + (r - right) % w
        rectangles.append((x, y, end, y + h))
        expected_y += h
    assert expected_y == height
    # The full runs must agree on an exact cover after clipping to the
    # first and last columns, whose incident tile origins were prescribed.
    area = 0
    for i, (l, d, r, u) in enumerate(rectangles):
        assert 0 <= d < u <= height and l < r
        area += (min(r, right) - max(l, 0)) * (u - d)
        for x, y, w, h in rectangles[:i]:
            assert r <= x or l >= w or u <= y or d >= h
    assert area == height * right
    return cuts


def main():
    total = nswaps = 0
    example = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1))
    cuts = swap_layout(example, example[3:] + example[:3], 2, 3)
    assert cuts == [2, 10, 11, 18, 13, 21]
    for a, b in ((2, 3), (3, 5), (5, 7)):
        for n in range(1, 7):
            for r in range(n + 1):
                for s, t in product(interleavings(n, r), repeat=2):
                    nswaps += len(swap_layout(s, t, a, b))
                    total += 1
    print("figure cuts", cuts)
    print("physical interleavings", total, "scheduled exchanges", nswaps)


if __name__ == "__main__":
    main()
