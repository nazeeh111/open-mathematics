"""An edge-axis construction for two triangulated polygonal chains.

Input A,B are lists of triples (l,i,r), l<i<r, whose forests arise
on the two sides of the angular chain 0,1,...,m. Poles x,y have labels
m+1,m+2. We use the input triangle labels in space, never a subdivision.
"""

from itertools import combinations
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run the replay with assertions enabled.")


def index(T, m):
    nodes = {i: (l, i, r) for l, i, r in T}
    edge = {(l, r): i for l, i, r in T}
    assert len(nodes) == len(T) == len(edge)
    rim = [u for u in range(m + 1) if u not in nodes]

    def visit(l, r):
        if r == l + 1:
            return []
        i = edge[l, r]
        assert l < i < r
        return [i] + visit(l, i) + visit(i, r)

    order = [i for l, r in zip(rim, rim[1:]) for i in visit(l, r)]
    assert sorted(order) == sorted(nodes)
    return nodes, edge, rim, order


def fans_fast(nodes):
    # Along a chain edge the two child fans of a pivot attach in order.
    # Emit the fan from its left boundary edge to its right boundary edge.
    edge = {(l, r): i for i, (l, _, r) in nodes.items()}
    res = {}
    for i, (l, _, r) in nodes.items():
        a, b = l, r
        left = []
        right = []
        while i - a > 1:
            j = edge[a, i]
            left.append((a, j, i))
            a = j
        while b - i > 1:
            j = edge[i, b]
            right.append((i, j, b))
            b = j
        res[i] = tuple(left[::-1] + [(l, i, r)] + right)
    return res


def setup(m, A, B):
    a, ea, ra, oa = index(A, m)
    b, eb, rb, ob = index(B, m)
    assert ea.keys().isdisjoint(eb)
    sa = set()
    for i in oa:
        l, _, r = a[i]
        if l not in sa and r not in sa:
            sa.add(i)
    assert all(len(sa.intersection(t)) == 1 for t in A)
    return a, b, ea, eb, ra, rb, sa


def moves(a, b, i, sa, strict):
    l, _, r = a[i]
    u, _, v = b[i]
    if r - l == 2:
        if i - u >= 2:
            yield "cutA", -1
        if v - i >= 2:
            yield "cutA", 1
        return
    for d in [-1, 1]:
        j = i + d
        if a.get(j) != (j - 1, j, j + 1):
            continue
        # The leaf at j is a terminal triangle of the i-fan.
        if v - u == 2:
            yield "cutB", d
        elif (d == -1 and v - i >= 2) or (d == 1 and i - u >= 2):
            yield "turn", d

    for j in sorted(strict.get(i, ())):
        if j not in sa and j in b and (b[j][0], b[j][2]) in [(u, i), (i, v)]:
            yield "exchange", j


def sufficient(m, A, B, strict=None):
    strict = {} if strict is None else strict
    a, b, ea, eb, ra, rb, sa = setup(m, A, B)
    return all(any(moves(a, b, i, sa, strict)) for i in sa.intersection(b))


def solve(m, A, B, choose=0, verify=True, strict=None, tiles=(), D=None):
    """Use tested exchange pairs and optional convex tiles on the first side.

    With tiles, D is the signed homogeneous determinant oracle on four labels.
    Each input tile is its list of first-side triangle triples. All first-side
    root intervals with at least two triangles must be covered by these tiles.
    """
    strict = {} if strict is None else strict
    a, b, ea, eb, ra, rb, sa = setup(m, A, B)
    x, y = m + 1, m + 2
    fa = fans_fast(a)
    fb = fans_fast(b)
    if tiles:
        sa = {
            i
            for l, i, r in a.values()
            if (l, i, r) == (i - 1, i, i + 1) and l in ra and r in ra
        }
        singletons = {a[i] for i in sa}
        assert Counter(t for T in tiles for t in T) == Counter(set(A) - singletons)
        assert D is not None
    deleted = set()
    actions = {}
    blocks = {}

    def save(l, r, first, rest=()):
        assert l not in blocks
        blocks[l] = (r, tuple(first), tuple(rest))

    def cell(p, F):
        return [tuple(sorted((p,) + t)) for t in F]

    def solve_b(L, R, left=0, right=0):
        if R - L == 1:
            return True
        i = eb[L, R]
        if left or right:
            assert not (left and right)
            return solve_b(L, i, left, 0) and solve_b(i, R, 0, right)
        if i not in sa:
            save(i, i, cell(y, fb[i]))
            return solve_b(L, i, 0, 1) and solve_b(i, R, 1, 0)
        options = list(moves(a, b, i, sa, strict))
        if not options:
            return False
        op, d = options[choose % len(options)]
        actions[i] = (op, d)
        if op == "exchange":
            return solve_b(L, i) and solve_b(i, R)
        # Process all independent child intervals along the B fan. If
        # growth is on B, the chosen neighbor inherits a marked end.
        if op == "cutB":
            assert fb[i] == (b[i],)
            deleted.add(i)
            E = cell(x, fa[i])
            J = cell(x, fb[i])
            save(min(i, i + d), max(i, i + d), E + J if d < 0 else J + E)
            return True
        h = d if op == "cutA" else -d
        k = i + h
        fb_i = list(fb[i])
        u, v = (fb_i[0][0], i - 1) if h < 0 else (i + 1, fb_i[-1][2])
        assert u < v and i not in (u, v) and k in (u, v)

        # In the terminal interval [u,v] collect the smaller fan of k.
        def leftfan(u, k):
            out = []
            while k - u > 1:
                j = eb[u, k]
                out.append((u, j, k))
                u = j
            return out[::-1]

        def rightfan(k, v):
            out = []
            while v - k > 1:
                j = eb[k, v]
                out.append((k, j, v))
                v = j
            return out

        extension = leftfan(u, k) if h < 0 else rightfan(k, v)
        E = cell(y, extension + fb_i if h < 0 else fb_i + extension)
        if op == "cutA":
            deleted.add(i)
            J = cell(y, fa[i])
            assert len(J) == 1
            save(min(i, k), max(i, k), E + J if h < 0 else J + E)
        else:
            J = cell(x, fa[i])
            save(i - 1, i + 1, J if d < 0 else E, E if d < 0 else J)
        for t in fb_i:
            if t == b[i]:
                continue
            p, q = (w for w in t if w != i)
            if not solve_b(p, q, int(p == k), int(q == k)):
                return False
        return True

    for l, r in zip(rb, rb[1:]):
        if not solve_b(l, r):
            return None
    for i in sorted(sa):
        if i not in actions or actions[i][0] == "exchange":
            save(i, i, cell(x, fa[i]))
    if tiles:
        from tiles import fill

        used = {v for l, (r, _, _) in blocks.items() for v in range(l, r + 1)}
        for T in tiles:
            i, order = fill(T, x, used, D)
            save(i, i, order)
            used.add(i)
    R = [v for v in range(m + 1) if v not in deleted]
    ix = {v: i for i, v in enumerate(R)}
    spine = [(u, v, x, y) for u, v in zip(R, R[1:])]
    path = [spine[0]]
    ptr = 0
    for l, (r, P, Q) in sorted(blocks.items()):
        # In a two-site block, one of the two sites has disappeared.
        start = ix[l + 1 if l in deleted else l] - 1
        end = ix[r - 1 if r in deleted else r]
        assert start >= ptr
        path.extend(spine[ptr + 1 : start + 1])
        path.extend(P)
        if Q:
            assert end == start + 3
            path.extend([spine[start + 2], spine[start + 1]])
            path.extend(Q)
        else:
            assert end == start + 1
        path.append(spine[end])
        ptr = end
    path.extend(spine[ptr + 1 :])
    replacements = {}
    for i, (kind, j) in actions.items():
        if kind != "exchange":
            continue
        l, _, r = b[j]
        (u,) = set(b[i]) - {l, r}
        replacements[b[j] + (y,)] = [
            tuple(sorted(t)) for t in ((y, l, j, u), (l, r, j, u), (y, r, j, u))
        ]
    path = [z for t in path for z in replacements.get(t, [t])]
    if verify:
        boundary = (
            list(A)
            + list(B)
            + [(u, v, p) for rim, p in [(ra, x), (rb, y)] for u, v in zip(rim, rim[1:])]
            + [(0, x, y), (m, x, y)]
        )
        assert all(tuple(sorted(t)) == t for t in boundary + path)
        assert len(path) == len(set(path))
        if not tiles:
            assert len(path) == len(A) + len(B) + len(spine) + len(replacements)
        assert all(len(set(U) & set(V)) == 3 for U, V in zip(path, path[1:]))
        assert {0, x, y} <= set(path[0]) and {m, x, y} <= set(path[-1])
        faces = Counter(t for T in path for t in combinations(T, 3))
        assert max(faces.values()) <= 2
        if tiles:
            assert len([f for f, d in faces.items() if d == 1]) == len(boundary)
            return path, R, actions
        assert sorted(t for t, d in faces.items() if d == 1) == sorted(boundary)
        # Independent formal-chain equality. Give each hull triangle
        # the orientation determined by the disks A and B, then test
        # every internal triangle with its coefficient from both cells.
        if replacements:
            return path, R, actions
        from collections import defaultdict

        c = defaultdict(int)
        Aset = set(A)
        for T in path:
            # A triangles on increasing triples have boundary [l,i]+
            # [i,r]-[l,r], so coning from the high label x takes sign -.
            coef = -1 if (x in T and y in T) or T[:3] in Aset else 1
            for k in range(4):
                c[T[:k] + T[k + 1 :]] += coef * (-1) ** k
        assert all(c[t] == 0 for t, d in faces.items() if d == 2)
        assert all(c[t] == 1 for t in A) and all(c[t] == -1 for t in B)
        assert c[0, x, y] == 1 and c[m, x, y] == -1
    return path, R, actions


@lru_cache(None)
def trees(l, r):
    if r == l + 1:
        return [()]
    return [
        ((l, i, r),) + a + b
        for i in range(l + 1, r)
        for a in trees(l, i)
        for b in trees(i, r)
    ]


@lru_cache(None)
def forests(l, r):
    if l == r:
        return [()]
    return [
        a + b for i in range(l + 1, r + 1) for a in trees(l, i) for b in forests(i, r)
    ]


if __name__ == "__main__":
    import sys

    for m in range(2, int(sys.argv[1] if len(sys.argv) > 1 else 6) + 1):
        total = covered = achieved = 0
        changes = Counter()
        F = forests(0, m)
        for A in F:
            I = {(l, r) for l, i, r in A}
            for B in F:
                if any((l, r) in I for l, i, r in B):
                    continue
                total += 1
                good = sufficient(m, A, B)
                if good:
                    covered += 1
                solved = False
                for c in (0, 1):
                    ans = solve(m, A, B, c)
                    if good:
                        assert ans is not None
                    if ans:
                        solved = True
                        changes.update(t for t, d in ans[2].values())
                achieved += solved
        if m == 6:
            assert (total, covered, achieved) == (6743, 4923, 5801)
        print(m, total, covered, achieved, dict(changes), flush=True)
