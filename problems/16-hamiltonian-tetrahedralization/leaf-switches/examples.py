"""Triangulated spheres and four integer point sets for the paper.

Labels on the ring start at zero.  The stacking point is the origin.
No external files are read.
"""


def small():
    ring = tuple(range(6))
    inside = [7, 7, 7, 6, 6, 6]
    outside = [8, 9, 10, 10, 9, 8]
    faces = [(i, (i + 1) % 6, row[i])
             for row in (inside, outside) for i in ring]
    faces += [(0, 6, 7), (1, 8, 9), (2, 9, 10),
              (3, 6, 7), (4, 9, 10), (5, 8, 9)]
    return ring, faces, (1, 8, 9)


def family(m):
    """The ring of length m+5 with a site of degree m+3."""
    if m < 3:
        raise ValueError('m must be at least three')
    k = m + 5
    x, y = k, k + 1
    c = [k + 2 + j for j in range(m + 1)]
    ring = tuple(range(k))
    inside = [y] * (m + 3) + [x, x]
    outside = [c[1], c[0], c[0]] + c[1:] + [c[m], c[m - 1]]
    faces = [(i, (i + 1) % k, row[i])
             for row in (inside, outside) for i in ring]
    faces += [(0, x, y), (m + 3, x, y)]
    faces += [(0, c[j], c[j + 1]) for j in range(1, m - 1)]
    faces += [(1, c[0], c[1]), (m + 4, c[m - 1], c[m])]
    faces += [(j + 2, c[j - 1], c[j]) for j in range(1, m + 1)]
    return ring, faces, (1, 2, c[0])


def double(k):
    """Two rings, each of length k, and two cap sites."""
    if k < 4:
        raise ValueError('use k >= 4')
    faces = []
    for i in range(k):
        j = (i+1) % k
        faces += [(2*k, i, j), (2*k+1, k+i, k+j),
                  (i, j, k+i), (j, k+i, k+j)]
    return set(range(k)) | {2*k+1}, faces


SMALL = [
    (630, 855, 4131), (0, 0, 2000), (8, 1538, 2155),
    (166, 1271, 2855), (37, 1895, 2310), (8519, 6720, 16000),
    (391, 1114, 3857), (71, 170, 2342), (2000, 0, 2000),
    (0, 2000, 2000), (19, 1775, 2222),
]

HIGH = [
    (57819, 992768, 11034716), (0, 0, 10000000),
    (10000000, 0, 10000000), (9018336, 22036853, 32660180),
    (2344289, 39393217, 50679763), (1484137, 25477867, 36554520),
    (1324534, 22752043, 33701212), (1003273, 17230839, 27952773),
    (1237895, 21267164, 32151449), (135256, 2321692, 12420338),
    (1393978, 23879982, 34935067), (0, 10000000, 10000000),
    (3910507, 68812200, 80000000), (2042571, 35364963, 46555525),
    (1376125, 23654381, 34625233), (1273520, 21878622, 32788804),
]


def many(r):
    """Construct the star and path pieces, identify the specified holes."""
    if r < 1:
        raise ValueError('use at least one piece')
    parent = {}
    parts, cuts, groups = [], [], []

    def make(L, holes, starts):
        root = len(parent)
        B = [root + j for j in range(4*L)]
        center = root + 4*L
        C = [center + 1 + j for j in range(L + 1)]
        Y = {h: center + L + 1 + h for h in range(1, L+1)}
        parent.update((u, u) for u in range(root, root + 6*L+2))
        tips = defaultdict(list)
        inward = center
        outward = C[0]
        faces, first, spokes = [], {}, {}
        for i in range(4*L):
            b = B[i]
            t = i//2
            h = t+1 if t < L else 2*L-t
            if i % 4 == 0:
                inward = Y[h]
                faces.append((b, center, inward))
            elif i % 4 == 2:
                faces.append((b, center, inward))
                inward = center
            else:
                tips[h].append(b)
                if i % 4 == 1:
                    first[h] = b
                    spokes[h] = (B[i-1], b, inward)
                if h not in holes:
                    faces.append((b, C[h-1], C[h]))
                outward = C[h] if t < L else C[h-1]
            nxt = B[(i+1) % (4*L)]
            faces.extend(((b, nxt, inward), (b, nxt, outward)))
        parts.append((set(B), faces))
        cuts.append({h: (C[h-1], first[h], C[h], next(b for b in tips[h] if b != first[h]))
                     for h in holes})
        for j in starts:
            groups.append([spokes[h] for h in range(j, j+3)])
        return (first[1], C[0], C[1])

    from collections import defaultdict
    F = make(4*r, range(5, 4*r, 4), range(2, 4*r, 4))
    for i in range(1, r):
        make(4, [4], [1])
        for v, u in zip(cuts[i][4], cuts[0][4*i+1]):
            parent[v] = u
    colors = {parent[v] for B, faces in parts for v in B}
    faces = [tuple(parent[v] for v in t) for B, T in parts for t in T]
    return (colors, faces, F), groups


def stretch(data, x, y, length):
    """Replace the red edge xy by a path in the two incident triangles."""
    if length < 1:
        raise ValueError('use a positive length')
    blue, T, F = data
    assert not ({x, y} <= set(F))
    tips = [next(v for v in t if v not in (x, y))
            for t in T if {x, y} <= set(t)]
    assert len(tips) == 2 and set(tips) <= set(blue)
    start = 1+max(max(t) for t in T)
    chain = [x] + list(range(start, start+length-1)) + [y]
    faces = [t for t in T if not {x, y} <= set(t)]
    faces += [(b, a, c) for b in tips for a, c in zip(chain, chain[1:])]
    return blue, faces, F


def strip(s):
    return stretch(small(), 9, 10, s)


def eight(s):
    inside = (9, 10, 10, 9, 8, 8, 8, 8)
    outside = (11, 12, 13, 14, 14, 13, 12, 11)
    ring = tuple(range(8))
    faces = [(i, (i+1) % 8, row[i])
             for row in (inside, outside) for i in ring]
    faces += [(i, row[i-1], row[i]) for row in (inside, outside)
              for i in ring if row[i-1] != row[i]]
    return stretch((ring, faces, (5, 6, 13)), 13, 14, s)


STRIP = [
    (952, 605, 2500), (0, 0, 500), (70, 510, 924), (134, 610, 1150),
    (70, 586, 835), (497, 704, 1421), (391, 789, 1832), (177, 478, 1352),
    (500, 0, 500), (0, 500, 500), (103, 590, 1014), (31, 531, 669),
    (72, 566, 874),
]

EIGHT = [
    (2787, 2176, 6539), (2417, 3910, 8305), (1131, 3582, 5846),
    (554, 2682, 6168), (541, 1548, 4938), (0, 0, 2000), (2000, 0, 2000),
    (2498, 1115, 4271), (2186, 1159, 6213), (2432, 3643, 10000),
    (1650, 3715, 8126), (2420, 2888, 6472), (2173, 2857, 5820),
    (0, 2000, 2000), (293, 1320, 4113), (90, 1231, 2916),
    (148, 839, 3184), (187, 907, 3409), (117, 553, 2870),
]
