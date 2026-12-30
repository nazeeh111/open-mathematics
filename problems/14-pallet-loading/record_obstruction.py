"""Independent finite exclusion by projecting records. Uses no article code.

The only geometric relaxation is that x positions are forgotten after
projecting. Any feasible record list would appear in this search.
"""
from collections import defaultdict


def candidates(W, H, a, b, d, vertical, target):
    """All single-record row vectors, keyed by their orientation count."""
    D = d*(d+2)
    tile_height, tile_width = (b, a) if vertical else (a, b)
    unit_h, unit_w = (d+1, d-1) if vertical else (d, d)
    max_cols = W//tile_width
    projected = [max((d+1)*i+d*((y-i*b)//a) for i in range(y//b+1))
                 for y in range(H+1)]
    assert projected[-1] == D
    by_count = defaultdict(set)
    by_count[0].add((0,)*D)
    for rows in range(1, H//tile_height+1):
        height = rows*tile_height
        for times in range(1, 2+(H-height)//b if height <= b else 2):
            starts = {tuple(projected[y+j*b] for j in range(times))
                      for y in range(H-height-(times-1)*b+1)}
            for first in range(1, max_cols+1):
                for slope in (range(-max_cols+1, max_cols) if times > 1 else (0,)):
                    counts = [first+i*slope for i in range(times)]
                    total = sum(counts)*rows
                    if min(counts) <= 0 or max(counts) > max_cols or total > target:
                        continue
                    for ys in starts:
                        vector = [0]*D
                        for count, y in zip(counts, ys):
                            for t in range(y, y+unit_h*rows):
                                vector[t] += unit_w*count
                        by_count[total].add(tuple(vector))
    return by_count


def pair_sums(group, target):
    """Sums in an integer encoding with enough bits per row to avoid carries."""
    return {u+v for x in range(target//2+1)
            for u in group[x] for v in group[target-x]}


def complements(left, width, slack, divisor):
    """All row vectors of the other pair, whose entries are multiples of divisor.

    The three checked boards have normalized waste 3. The remaining pair
    has column width 2 or 3, so it can leave at most one more column
    beyond the unavoidable row remainders.
    """
    if max(left) > width:
        return
    residual = [width-u for u in left]
    extra = slack-sum(v % divisor for v in residual)
    if extra < 0 or extra % divisor:
        return
    exact = [v-v % divisor for v in residual]
    if extra == 0:
        yield tuple(exact)
        return
    assert extra == divisor
    for i, v in enumerate(exact):
        if v >= extra:
            exact[i] -= extra
            yield tuple(exact)
            exact[i] += extra


def at_most_four(W, H, a, b, d, k, ell):
    """Existence in the projected relaxation, by meet in the middle."""
    assert b-a > 0 and (d-1)*(b-a)+1 == a and W == d*(b-a)*a and H == d*b+a
    width = d*(d-1)*(b-a)
    slack = width*d*(d+2)-d*d*k-(d*d-1)*ell
    assert slack == 3
    X = candidates(W, H, a, b, d, False, k)
    Y = candidates(W, H, a, b, d, True, ell)

    # Each row in a single record uses at most width, hence no sum of
    # two records can carry into the digit reserved for another row.
    shift = (2*width).bit_length()

    def key(row):
        return sum(v << (i*shift) for i, v in enumerate(row))

    def index(group, target):
        return {n: {key(row) for row in group[n]} for n in range(target+1)}

    Xkeys = index(X, k)
    Ykeys = index(Y, ell)

    def split(first, total, second, encoded, other, divisor):
        # One record contributes all of 'total'. Three can share 'other'.
        for used in range(other+1):
            right = None
            for a1 in first[total]:
                for a2 in second[used]:
                    left = tuple(u+v for u, v in zip(a1, a2))
                    for rest in complements(left, width, slack, divisor):
                        if right is None:
                            right = pair_sums(encoded, other-used)
                        if key(rest) in right:
                            return True
        return False

    def balanced():
        right = pair_sums(Ykeys, ell)
        for x in range(k//2+1):
            for r in X[x]:
                for s in X[k-x]:
                    left = tuple(u+v for u, v in zip(r, s))
                    if any(key(rest) in right for rest in complements(left, width, slack, d-1)):
                        return True
        return False

    return split(X, k, Y, Ykeys, ell, d-1), balanced(), split(Y, ell, X, Xkeys, k, d)


def main():
    examples = {
        (30, 26, 5, 7, 3, 9, 12): (False, True, False),
        (63, 37, 7, 10, 3, 11, 21): (False, False, False),
        (234, 70, 13, 19, 3, 17, 48): (False, True, False),
    }
    print('Board   1H+3V  2H+2V  3H+1V   (projected relaxation)')
    for data, expected in examples.items():
        answer = at_most_four(*data)
        assert answer == expected, (data, answer)
        print(f'{data[0]}x{data[1]}', *answer)


if __name__ == '__main__':
    main()
