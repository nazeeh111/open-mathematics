"""Explicit covers. The only auxiliary symbols are exterior cap names."""

from geometry import key, rel


def optimum(k, r, d):
    assert k >= 4 and k % 2 == 0 and 0 <= r <= k and d >= 0
    return max(1, (r - d + 1) // 2)


def lifted(k, G, L, K, r, d):
    """Return actual cells in traversed order, prescribed interfaces and losses."""
    p = optimum(k, r, d)
    e = 2 * p
    m = max(e, r)
    h = m - e
    a = k - m
    assert 0 <= h <= d and m >= 2
    x, y = k + 2, k + 3

    def pole(i):
        return x if i % 2 else y

    def seam(i):
        return ("out", i, i + 1)

    def aux(i, j):
        return ("in", i - 1, j)

    def row(*seq):
        for X in seq:
            if X not in adj:
                adj[X] = []
        for U, V in zip(seq, seq[1:]):
            assert U != V and V not in adj[U]
            adj[U].append(V)
            adj[V].append(U)

    adj = {}
    left = {}
    right = {}
    shifted = []
    for i in range(1, a + 1):
        g = (pole(i),) + G[i - 1][1:] + (pole(i + 1),)

        def cell(T):
            return rel(g, tuple(map(int, T)))

        A, B, C, D, E, F, H, I, J, S, T = map(
            cell, "1248 0135 0236 1478 0157 2478 0267 0357 0367 0178 0278".split()
        )
        row(A, D, aux(i, 1), E, S)
        row(B, I, aux(i, 3), J, C, H, aux(i, 2), F, T)
        left[i] = B
        right[i] = A
        shifted.append((S, T))
    # The omitted cap in a passage runs over 147 and 157.
    if a:
        off = set(range(k - h, k))
    elif e >= 4:
        off = set(range(2, h + 2))
    else:
        off = set(range(2, k - 1)) | {k}
    assert len(off) == h
    base = {}
    broken = set()
    for i in range(a + 1, k + 1):
        g = G[i - 1]
        base[i] = key(*g[1:4], pole(a + 1))
        f = base[i]
        # The last patch uses the version reflected through a
        # permutation of the three public corners.
        if i == k and i not in off:
            g = (None, g[1], g[3], g[2], g[5], g[4], g[6], g[7])
        if not a and e == 2 and i == k - 1:
            g = (None, g[1], g[3], g[2], g[5], g[4], g[6], g[7])

        def aux_local(j):
            t = G[i - 1].index(g[j])
            return aux(i, t)

        z = aux(i, 1)
        u = g + (L[z],)

        def cell(T):
            return rel(u, tuple(map(int, T)))

        if i in off:
            A, P, Q, D, B, C, E = map(
                cell, "1234 2347 2367 3457 1345 1458 4578".split()
            )
            # In the last patch A is on F and B is the left interface.
            row(A, P, aux(i, 2), Q, aux(i, 3), D, E, C, B)
            if i == k:
                row(f, A)
            left[i] = B
            right[i] = A
            broken.add(z)
        else:
            Z, U, V, B, C = map(cell, "1234 1347 2347 1357 2367".split())
            if i in (1, k):
                row(Z, V, aux_local(2), C, aux_local(3), B, aux_local(1), U)
            else:
                row(Z, f)
                row(B, aux_local(1), U, V, aux_local(2), C, aux_local(3))
            if g == G[i - 1]:
                right[i] = Z
                left[i] = B
            else:
                left[i] = Z
                right[i] = B
    for i in range(1, k):
        row(right[i], seam(i), left[i + 1])

    def axis(i, j):
        return key(x, y, i, j)

    J = list(range(a + 1, k + 2, 2))
    if J[-1] != k + 1:
        J.append(k + 1)
    spine = [axis(i, j) for i, j in zip(J, J[1:])]
    initial = axis(0, 1)
    if a:
        row(left[1], initial, shifted[0][0])
        for j in range(a - 1):
            row(shifted[j][1], shifted[j + 1][0])
        row(shifted[-1][1], *spine, base[k])
        for i in range(a + 1, k):
            # Use all consecutive base links other than the indicated matching.
            if i in range(a + 2, k - 1 - h, 2):
                continue
            row(base[i], base[i + 1])
    else:
        row(base[1], initial, *spine, base[k])
        for i in range(1, k):
            if (e == 2 and i == k - 1) or (e >= 4 and i in range(h + 2, k, 2)):
                continue
            row(base[i], base[i + 1])

    assert all(1 <= len(N) <= 2 for N in adj.values())
    assert set(t for t in adj if t in K) == set(K) - broken
    traces = []
    visited = set()
    for start, N in adj.items():
        if len(N) != 1 or start in visited:
            continue
        path = [start]
        visited.add(start)
        while True:
            tail = [v for v in adj[path[-1]] if v not in visited]
            if not tail:
                break
            (v,) = tail
            path.append(v)
            visited.add(v)
        traces.append(path)
    assert len(traces) == p and visited == set(adj)

    def add_caps(seq):
        out = []
        for j, C in enumerate(seq):
            if C not in K:
                out.append(C)
                continue
            A, B = K[C]
            if j:
                if len(set(out[-1]) & set(A)) != 3:
                    A, B = B, A
            elif len(set(seq[j + 1]) & set(B)) != 3:
                A, B = B, A
            out.extend((A, B))
        return out

    return (
        list(map(add_caps, traces)),
        set(key(*G[j][1:4]) for j in range(a, k)),
        broken,
    )
