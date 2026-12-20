"""Small geometric replays of the sampled word and column-joining proofs.

This enumerates cells for auditing. To check a certificate of large
dimensions without expansion use cyclic.verify_grids.
"""
from itertools import product

from cyclic import Grid, verify_grids
from wall_words import align, reduced_word, word_core


def cells(W, H, a, b, n, grids):
    if not verify_grids(W, H, a, b, n, grids):
        raise ValueError("invalid certificate")
    col = [[None]*H for _ in range(W)]
    count = 0
    for g in grids:
        for i, j in product(range(g.columns), range(g.rows)):
            x, y = g.x+g.w*i, g.y+g.h*j
            for u, v in product(range(x, x+g.w), range(y, y+g.h)):
                assert 0 <= u < W and 0 <= v < H and col[u][v] is None
                col[u][v] = (x, y, g.w, g.h)
            count += 1
    assert count == n
    return col


def words(W, H, a, b, n, grids):
    col = cells(W, H, a, b, n, grids)
    sample = word_core(W, H, a, b, n)
    assert sample is not None and sample.excess == 1
    S = sample.board.S
    holes = [[] for _ in range(b)]
    for x, c in enumerate(col):
        for y, tile in enumerate(c):
            if tile is None:
                holes[y % b].append(x)
    good = {j for j in range(b) if len(range(j, H, b)) == S and len(holes[j]) == 1}
    assert len(good) == b-sample.board.F
    checked = 0
    for x, c in enumerate(col):
        if None in c:
            continue
        # Read from each wall, with a proper subcollection as well.
        for test, phase in ((lambda d: d > x, 0), (lambda d: d < x, W % b)):
            whole = sorted(t for t in good if test(holes[t][0]))
            for T in (whole, whole[::2]):
                if not T:
                    continue
                rows = [y for y in range(H) if y % b in T]
                labels = tuple(-1 if c[y][2] == a else c[y][0] % b for y in rows)
                assert reduced_word(labels, len(T)) == reduced_word(
                    (phase,)*len(labels), len(T))
                changes = sum(i != j for i, j in zip((phase,)+labels, labels))
                assert changes <= 2*S
                checked += 1
        # Form pieces independently of the word reduction.
        split = {0, b}
        profiles = {}
        last = {}
        for t in range(b):
            vec = tuple(c[y] for y in range(t, H, b))
            profiles[t] = tuple((w, l+w-x) for l, _, w, _ in vec)
            for _, v, w, h in vec:
                if w == a:
                    split.update((v % b, (v+h) % b))
            if t not in good:
                split.update((t, t+1))
                continue
            side = holes[t][0] < x
            if side in last and last[side] != profiles[t]:
                split.add(t)
            last[side] = profiles[t]
        cuts = sorted(split)
        assert len(cuts)-1 <= 20*(11+a+S+sample.board.F)
        for l, r in zip(cuts, cuts[1:]):
            vecs = set(profiles[t] for t in range(l, r))
            assert len(vecs) <= 2
            if len(vecs) == 2:
                X, Y = vecs
                diff = [(p, q) for p, q in zip(X, Y) if p != q]
                assert len(diff) == 1 and diff[0][0][0] == diff[0][1][0] == b
                assert len({t % a for t in range(l+1, r)
                            if profiles[t] != profiles[t-1]}) == 1
    assert checked
    return checked


def two_exchanges(d):
    # Advance the horizontal rows by one in two exchanges with a
    # vertical band. The two gap columns are congruent modulo b.
    a, b = 5, 5*d+2
    W, H = 6*b+1, 4*b+4
    s, t = b+3, 2*b+1
    grids = (
        Grid(0, 0, b, a, 4, s//a), Grid(4*b+1, b, b, a, 2, s//a),
        Grid(0, s, b, a, 2, t//a), Grid(2*b+1, s+b, b, a, 4, t//a),
        Grid(0, s+t, a, b, (2*b+1)//a, 1),
        Grid(2*b, s, a, b, (2*b+1)//a, 1),
        Grid(4*b, 0, a, b, (2*b+1)//a, 1),
    )
    n, r = divmod(W*H-b-4, a*b)
    assert not r
    return W, H, a, b, n, grids


def striped(a, b, q, periods):
    """Omit one unit of width at the specified period in each row."""
    H, W = len(periods)*a, q*b+1
    out = []
    for j, i in enumerate(periods):
        if i:
            out.append(Grid(0, j*a, b, a, i, 1))
        if i < q:
            out.append(Grid(i*b+1, j*a, b, a, q-i, 1))
    return W, H, a, b, q*len(periods), tuple(out)


def join():
    # At x=1 and 1+3b the offsets are b-1 or b. Protect residue 1
    # and the special row, both in the first slot.
    a, b, q = 3, 23, 8
    j = (q, q, 0, 2, 0, q, 0, q)
    original = striped(a, b, q, j)
    left = tuple(int(i == 0) for i in j)
    right = tuple(int(i <= a) for i in j)
    # Use whole slots as units. Repeating a slot amounts to adding
    # a rows at one unprotected residue of the slot.
    mult, other = align(left[1:], right[1:], 1)
    L = [j[0]]+[i for i, k in zip(j[1:], mult) for _ in range(k)]
    R = [j[0]]+[i for i, k in zip(j[1:], other) for _ in range(k)]
    c = b+a*(len(L)-len(j))
    assert c > b and len(L) == len(R)
    X, Y = striped(a, c, q, L), striped(a, c, q, R)
    ls, rs = cells(*X), cells(*Y)
    kept = []
    for row, (i, k) in enumerate(zip(L, R)):
        x = ls[1][row*a]
        y = rs[1+a*c][row*a]
        assert x[0]+c-1 <= y[0]+c-(1+a*c)
        # If the right portion extends farther, a unit vacancy is
        # created immediately after the left tile.
        kept.append(0 if i == 0 else 1 if k <= a else k-a)
    new = striped(a, c, q-a, kept)
    actual = cells(*new)
    for x in range(new[0]):
        for y in range(new[1]):
            box = actual[x][y]
            p = ls[1][y]
            t = rs[1+a*c][y]
            if x < 1:
                assert box == ls[x][y]
            elif x < p[0]+c:
                assert box == p
            elif x < t[0]+c-a*c:
                assert box is None
            else:
                h = rs[x+a*c][y]
                assert box == (None if h is None else (h[0]-a*c, *h[1:]))
    # Here the return is direct. Delete the excess horizontal
    # slots and retain the special row and the protected slot.
    back = striped(a, b, q-a, kept[:len(j)])
    cells(*back)
    assert back[4]+back[1] == original[4]
    return sum(words(*p) for p in (original, X, Y, new, back)), c


def main():
    checked, c = join()
    print("joined width periods 8 to 5, vertical period 23 to", c, "to 23")
    for d in range(1, 10):
        checked += words(*two_exchanges(d))
    print("14 layouts, selected words", checked)


if __name__ == "__main__":
    main()
