"""Three folded blocks. Try the explicit disjoint-transversal construction."""
from collections import Counter, defaultdict
from latin import audit, prime, prolong, radius
from packing import represent


def multiplicities(p, anchors):
    m = (p-1)//2
    X = range(1, m+1)
    C = m + 1
    inv = [0] + [pow(y, -1, p) for y in X]
    M = [[0] + [radius(a*y, p) for y in X] for a in anchors]
    forbidden = set(anchors)
    seen = set()
    patterns = []

    def label(y, t):
        return radius((C-t)*inv[y], p)
    for index, a in enumerate(anchors):
        z = M[index]
        y_of = [0] * C
        for j, v in enumerate(z):
            y_of[v] = j
        pre = [[] for _ in range(C)]
        for j in X:
            pre[label(j, z[j])].append(j)
        assert max(map(len, pre)) <= 2

        def swapcycle(J, want):
            if len(set(J)) != len(J):
                return False
            new = [z[j] for j in J[1:]+J[:1]]
            if any(v == row[j] for j, v in zip(J, new)
                   for row in M if row is not z):
                return False
            ls = [label(j, v) for j, v in zip(J, new)]
            old = [label(j, z[j]) for j in J]
            if want is not None:
                if ls[0] != want or any(q in forbidden for q in old):
                    return False
                free = ls[1:]
            else:
                if old[1] in forbidden:
                    return False
                free = ls
            if (len(set(free)) < len(free) or
                    any(q in forbidden or len(pre[q]) == 2 for q in free)):
                return False
            for j, q in zip(J, old):
                pre[q].remove(j)
            for j, v, q in zip(J, new, ls):
                pre[q].append(j)
                z[j] = v
                y_of[v] = j
            seen.update(J)
            return True

        for u in anchors:
            if len(pre[u]) == 2:
                y = pre[u][0]
                if not any(swapcycle([y, w], None) for w in X):
                    return None
            if not pre[u]:
                found = False
                for y in X:
                    t = C - radius(u*y, p)
                    j = y_of[t]
                    if y in seen or j in seen:
                        continue
                    if label(y, z[y]) in forbidden or label(j, z[j]) in forbidden:
                        continue
                    if any(row[y] == t for row in M if row is not z):
                        continue
                    if any(swapcycle([y, j, w], u) for w in X):
                        found = True
                        break
                if not found:
                    return None
        assert sorted(z) == list(range(C))
        assert sum(z[y] != radius(a*y, p) for y in X) <= 3*len(anchors)
        assert max(map(len, pre)) <= 2 and all(len(pre[u]) == 1 for u in anchors)
        patterns.append(pre)
    return M, patterns


def arrange(p, anchors, correction=None):
    m = (p-1)//2
    X = range(1, m+1)
    s = len(anchors)
    assert prime(p) and s and set(anchors).issubset(X)
    if correction is not None:
        assert s == 1
        M = [[0] + [radius(anchors[0]*y, p) for y in X]]
        for c in correction:
            for a, b in zip(c, c[1:]):
                M[0][a], M[0][b] = M[0][b], M[0][a]
        pre = [[] for _ in range(m+1)]
        for y in X:
            pre[radius((m+1-M[0][y])*pow(y, -1, p), p)].append(y)
        W = [pre]
    else:
        data = multiplicities(p, anchors)
        if data is None:
            return None
        M, W = data
    z = (0,) * s
    occurrences = defaultdict(list)
    for u in X:
        typ = tuple(len(b[u])-1 for b in W)
        if u in anchors:
            assert typ == z
        else:
            occurrences[typ].append(u)
    if any(max(map(abs, t)) > 1 for t in occurrences):
        return None
    if occurrences:
        N = Counter({v: len(w) for v, w in occurrences.items()})
        bag = None
        for variant in ((0, 1, 24) if p > 1000 else (0, 1)):
            bag = represent(N, variant)
            if bag is not None:
                break
        if bag is None:
            return None
    else:
        bag = {}
    J = range(3)
    F = [[0] + list(X) for _ in J]
    signs = [[0] + [1]*m for _ in range(s)]
    for key, count in bag.items():
        if len(key) == 1:
            continue
        for _ in range(count):
            triple = [occurrences[v].pop() for v in key]
            for i, u in enumerate(triple):
                for j in J:
                    F[j][u] = triple[(i+j) % 3]
            for l in range(s):
                D = [len(W[l][u]) for u in triple]
                if D != [1, 1, 1]:
                    a, b = D.index(2), D.index(1)
                    signs[l][W[l][triple[a]][1]] = -1
                    signs[l][W[l][triple[b]][0]] = 1 if (a-b) % 3 == 1 else -1
    assert all(sorted(r) == list(range(m+1)) for r in F)
    assert all(r[x] == x for r in F for x in anchors)
    # Invert one permutation per block, then list the selected row in each column.
    G = [[0]*(m+1) for _ in J]
    for j in J:
        for x in X:
            G[j][F[j][x]] = x
    T = []
    for k, V in enumerate(M):
        rows = []
        for y in X:
            u = radius((m+1-V[y])*pow(y, -1, p), p)
            for j in J:
                x, i = G[j][u], (j + signs[k][y]) % 3
                assert i != j and m+1-radius(F[j][x]*y, p) == V[y]
                rows.append(3*(x-1)+i)
        assert sorted(rows) == list(range(3*m))
        T.append(rows)
    assert all(len(set(col)) == s for col in zip(*T))
    return F, T


def table(p, data):
    F, T = data
    m = (p-1)//2
    X = range(1, m+1)
    J = range(3)
    B = []
    for x in X:
        for i in J:
            row = []
            for y in X:
                for j in J:
                    z = radius(F[j][x]*y, p)
                    t = z if i == j else m+1-z
                    row.append(3*(t-1)+(i+j) % 3)
            B.append(row)
    return prolong(B, T)


def check(p, anchors, perm=None):
    data = arrange(p, anchors, perm)
    if data is None:
        return False
    m = (p-1)//2
    n = 3*m+len(anchors)
    if n <= 210:
        P = table(p, data)
        groups = [range(i, 3*m, 3) for i in range(3)]
        result = audit(P, groups, m)
        assert result[3] <= 120*n*(1+len(anchors))
        print("Full", p, anchors, "n, v, pairs, 3E, 3I, bad", *result, flush=True)
    else:
        print("All transversal cells", p, anchors, len(anchors)*3*m, flush=True)
    return True


if __name__ == "__main__":
    for p, tweak in [(3, []), (7, []), (11, [(1, 2)]), (59, [(1, 3)]),
                     (61, [(15, 16, 17)]), (67, [])]:
        assert check(p, [1], tweak)
    assert arrange(5, [1]) is None
    for s in [2, 3, 4]:
        assert any(check(p, list(range(1, s+1))) for p in
                   [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 101, 503,
                    2003, 10007, 65537, 100003])
