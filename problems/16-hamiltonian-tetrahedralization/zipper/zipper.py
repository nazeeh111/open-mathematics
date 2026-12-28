"""Construct the two colors and check the corresponding single dual cycle."""

from collections import Counter, defaultdict
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

RED, BLUE = 0, 1


def edge(i, j):
    return (i, j) if i < j else (j, i)


def sides(t):
    return {edge(i, j) for i, j in combinations(t, 2)}


def certify_disk(triangles, n):
    """Check recursively that the given triples triangulate the cyclic polygon."""
    counts = Counter(e for t in triangles for e in sides(t))
    assert len(triangles) == n - 2 and len(counts) == 2*n - 3
    assert all(len(t) == len(set(t)) == 3 and min(t) >= 0 and max(t) < n
               for t in triangles)
    rim = {edge(i, (i+1) % n) for i in range(n)}
    assert {e for e, k in counts.items() if k == 1} == rim
    assert all(k <= 2 for k in counts.values())
    faces = {tuple(sorted(t)) for t in triangles}
    pending = [(0, n-1)]
    while pending:
        a, b = pending.pop()
        if b == a+1:
            continue
        w, = [z for z in range(a+1, b) if (a, z, b) in faces]
        faces.remove((a, w, b))
        pending.extend(((a, w), (w, b)))
    assert not faces
    return set(counts), rim


class Pair:
    """X[0] is the opening. The order 0,...,n-1 follows the common boundary."""

    def __init__(self, X, Y):
        self.X, self.Y = list(X), list(Y)
        self.root = tuple(sorted(X[0]))
        self.n = n = len(X) + 2
        assert n >= 4
        ex, rim = certify_disk(X, n)
        ey, _ = certify_disk(Y, n)
        assert ex & ey == rim
        self.links = [set() for _ in range(n)]
        for i, j in ey - rim:
            self.links[i].add(j)
            self.links[j].add(i)
        self.chains = {}
        self.apex = {}
        for u, v in zip(self.root, self.root[1:] + self.root[:1]):
            q = list(range(u, v+1)) if u < v else list(range(u, n)) + list(range(v+1))
            vertices = set(q)
            assert all(not (self.links[i] & vertices) for i in q)
            self.chains[u, v], self.chains[v, u] = q, q[::-1]
            pending = [(0, len(q)-1)]
            while pending:
                i, j = pending.pop()
                if j == i+1:
                    continue
                k, = [k for k in range(i+1, j)
                      if edge(q[i], q[k]) in ex and edge(q[k], q[j]) in ex]
                self.apex[edge(q[i], q[j])] = q[k]
                if i+1 == k == j-1:
                    assert len(self.links[q[k]]) >= 2
                pending.extend(((i, k), (k, j)))
        assert len(self.apex) == n-3
        self.ears = [t for t in Y if len(sides(t) & rim) == 2]
        self.ends = [r for r in self.root if not self.links[r]]
        assert len(self.ears) == len(self.ends) in (2, 3)
        self.center = [set(t) for t in Y if not sides(t) & rim]
        assert len(self.center) == len(self.ears)-2

    def paint(self, chain, left, right, foreground, split=None):
        """Color one branch, optionally splitting directly before a given site."""
        head, tail = chain[0], chain[-1]
        out = {head: left, tail: right}
        intervals = []
        if split is None:
            intervals.append((head, tail, foreground, False))
        else:
            assert left != right and split in chain[1:]
            index = {a: i for i, a in enumerate(chain)}
            a, b = head, tail
            while edge(a, b) in self.apex:
                w = self.apex[edge(a, b)]
                if index[w] < index[split]:
                    out[w] = left
                    intervals.append((a, w, left, False))
                    a = w
                else:
                    out[w] = right
                    intervals.append((w, b, right, False))
                    b = w
            assert b == split

        while intervals:
            a, b, d, carry = intervals.pop()
            w = self.apex.get(edge(a, b))
            if w is None:
                assert not carry
                continue
            has_left = edge(a, w) in self.apex
            has_right = edge(w, b) in self.apex
            light = len(self.links[w]) < 2
            forward_left = forward_right = False
            if out[a] == out[b]:
                assert out[a] == d and not carry
                out[w] = 1-d
                if light:
                    assert has_left or has_right
                    forward_left = has_left
                    forward_right = not has_left
            elif not carry:
                out[w] = d
            elif out[a] != d:
                out[w] = d if has_left else 1-d
                forward_left = has_left
                forward_right = not has_left and light
            else:
                out[w] = d if has_right else 1-d
                forward_right = has_right
                forward_left = not has_right and light
            intervals.extend(((a, w, d, forward_left), (w, b, d, forward_right)))
        assert set(out) == set(chain)
        return out

    def solve(self, singleton):
        assert singleton in self.root
        if len(self.ends) == 2:
            a, b = self.ends
            c, = set(self.root) - {a, b}
            d = int(c == singleton)
            colors = {}
            for u, v, bg in ((a, b, 1-d), (a, c, d), (b, c, d)):
                colors.update(self.paint(self.chains[u, v], int(u == singleton),
                                         int(v == singleton), bg))
            case = "path"
        else:
            colors, case = self.three_arms(singleton)
        order = self.check(colors, singleton)
        return colors, case, order

    def three_arms(self, c):
        a, b = sorted(set(self.root) - {c})
        center, = self.center
        x = self.apex[edge(a, b)]
        U, = center & set(self.chains[a, b])
        if self.chains[a, b].index(x) < self.chains[a, b].index(U):
            a, b = b, a
        ab, ac, bc = self.chains[a, b], self.chains[a, c], self.chains[b, c]
        W, = center & set(ac)
        V, = center & set(bc)
        sub = ab[:ab.index(x)+1]
        P = self.paint(sub, RED, BLUE, BLUE)
        Q = self.paint(ac, RED, BLUE, BLUE)
        R = self.paint(bc, RED, BLUE, RED)
        T = self.paint(ab[ab.index(x):], BLUE, RED, BLUE)

        def pivot(i, j, first_chain, second_chain):
            # Use the third site of the noncentral triangle at the last chord.
            z, = [v for t in self.Y if {i, j} <= set(t) and set(t) != center
                  for v in set(t) - {i, j}]
            assert (z in first_chain) != (z in second_chain)
            return j if z in first_chain else i

        which, last = None, False
        if R[V] == RED:
            which, last, case = W, True, "red V"
        elif P[U] == BLUE:
            which, case = W, "blue U"
        elif Q[W] == BLUE:
            which, case = U, "blue W"
        else:
            pa = pivot(U, W, ab, ac)
            pb = pivot(U, V, ab, bc)
            pc = pivot(W, V, ac, bc)
            names = {U: 'U', W: 'W', V: 'V'}
            case = ''.join(names[z] for z in (pa, pb, pc))
            if (pb, pc) == (U, V):
                which, last = W, True
            elif (pb, pc) == (V, W):
                which, last = U, True
            elif (pb, pc) == (V, V):
                which = W if pa == U else U
            else:
                assert (pb, pc) == (U, W)
                which = pa

        s, other = (sub, Q) if which == U else (ac, P)
        z = which
        if last:
            z = next(i for i in reversed(s[1:s.index(which)+1])
                     if any(other.get(j) == BLUE for j in self.links[i]))
        changed = self.paint(s, RED, BLUE, BLUE, split=z)
        return changed | other | R | T, case

    def check(self, colors, singleton):
        """Reconstruct the dual contour independently. Return triangle numbers."""
        assert set(colors) == set(range(self.n))
        assert all(colors[r] == (r == singleton) for r in self.root)
        faces = self.X + self.Y
        def mixed(t):
            return len({colors[i] for i in t}) == 2
        assert all(mixed(t) for t in self.X + self.ears)
        incident = defaultdict(list)
        graph = [set() for _ in colors]
        for j, t in enumerate(faces):
            for a, b in sides(t):
                if mixed((a, b)):
                    incident[a, b].append(j)
                else:
                    graph[a].add(b)
                    graph[b].add(a)
        for d in (RED, BLUE):
            expected = {i for i in colors if colors[i] == d}
            seen = set()
            todo = [min(expected)]
            while todo:
                j = todo.pop()
                if j not in seen:
                    seen.add(j)
                    todo.extend(graph[j] - seen)
            assert seen == expected
        dual = defaultdict(set)
        for f, g in incident.values():
            dual[f].add(g)
            dual[g].add(f)
        assert all(len(ns) == 2 for ns in dual.values())
        path = [0, min(dual[0])]
        while path[-1]:
            nxt, = dual[path[-1]] - {path[-2]}
            path.append(nxt)
            assert len(path) <= len(faces)+1
        assert set(path[:-1]) == {j for j, t in enumerate(faces) if mixed(t)}
        assert len(path) == len(dual)+1
        return path[:-1]
