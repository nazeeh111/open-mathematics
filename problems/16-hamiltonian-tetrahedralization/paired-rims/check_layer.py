"""Proof checks, explicit trees and triangulated spheres for One triangular annulus."""
from collections import defaultdict
from functools import cache
from itertools import combinations, product

from crosscheck import count_cycles, dual, sphere
from states import (A, B, B2, B3, E, F, accepted, ear_seed, fork, glue, join, serial, states,
                    verify_families, verify_size)


def star(left, right):
    return left, 1, right


def L(t):
    return star(None, t)


def R(t):
    return star(t, None)


@cache
def evaluate(tree):
    """A leaf is None. An internal node stores (left, gap length, right)."""
    if tree is None:
        return A, "A"
    p, h, q = tree
    assert h in (1, 2, 3)
    P, x = evaluate(p)
    Q, y = evaluate(q)
    return join(P, Q, {1: B, 2: B2, 3: B3}[h]), x+"B"*h+y


def emit(tree, i, triangles):
    if tree is None:
        return i+1
    p, _, q = tree
    j = emit(p, i, triangles)
    k = emit(q, j, triangles)
    triangles.append((i, j, k))
    return k


def connected(graph, start):
    seen, stack = set(), [start]
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(graph[x])
    return seen


def verify_sphere(faces, n):
    """Euler characteristic, connected closed surface, links and 3-cycles."""
    assert len(faces) == 2*n-4 and len(set(map(frozenset, faces))) == len(faces)
    assert all(len(set(f)) == 3 for f in faces)
    assert set().union(*faces) == set(range(n))
    adj = dual(faces)  # every edge has exactly two incident triangles
    assert len(connected(adj, 0)) == len(faces)
    links = [defaultdict(set) for _ in range(n)]
    for face in faces:
        for x in face:
            y, z = set(face) - {x}
            links[x][y].add(z)
            links[x][z].add(y)
    nbr = [set(link) for link in links]
    for x, link in enumerate(links):
        assert all(len(edges) == 2 for edges in link.values())
        assert connected(link, next(iter(link))) == nbr[x]
        for y in link:
            assert nbr[x] & nbr[y] == link[y]
    return adj, nbr


T = (None, 2, None)
U = star(T, T)
S = L(L(U))
P = R(R(star(S, S)))
Q = R(R(U))
G = star(P, Q)
H = star(G, R(L(T)))
I = star(G, L(T))


def obstructions():
    # Requiring the two indicated annular edges in the heptagons.
    used_R = frozenset(s for s in A if "R" in s)
    used_L = frozenset(s for s in A if "L" in s)
    left = join(join(used_R, A), A)
    right = join(A, join(A, used_L))
    both = join(left, right)
    assert both == states("LU", "LURX", "LUVX", "LX", "LXRV", "RV",
                          "RVUX", "RX", "UX", "VX")
    assert both.isdisjoint(accepted())

    # The turn at F omits the preceding annular edge in each closure.
    bad, x = evaluate(R(R(L(T))))
    omit = accepted(left=states("RV"))
    assert omit == states("LXRU", "LXUV") and bad.isdisjoint(omit)
    assert bad & accepted() and x == "ABABBABABA"
    bad, x = evaluate(L(T))
    omit = accepted(B, left=states("RV"))
    assert omit == states("LRUV", "LXRU") and bad.isdisjoint(omit)
    assert bad & accepted(B) and x == "ABABBA"

    for tree, gap, m, n, d, answer in [
        (G, None, 21, 27, 6, states("LURV", "LURX", "LUVX", "LX", "LXRV", "RVUX", "UX", "VX")),
        (H, B, 25, 33, 7, states("LR", "LURV", "LURX", "LUVX", "RU", "RV", "RX", "VX")),
        (I, B2, 24, 33, 8, states("LURV", "LURX", "LUVX", "LV", "RV", "UV", "VX"))]:
        P, x = evaluate(tree)
        assert P == answer and not P & accepted(gap)
        assert x.count("BB") + int(gap == B2) == d
        word = "B" + x + {None: "BA", B: "BAB", B2: "BBAB"}[gap]
        assert word.count("A") == m and word.count("B") == n
        assert "BBB" not in word+word and "AA" not in word+word
        cap = []
        assert emit(tree, 0, cap) == m-1
        adj, _ = verify_sphere(sphere(cap, word), m+n)
        assert count_cycles(adj, m, n) == 0
        print("No cycle:", d, "counted even gaps,", m+n, "sites,", sorted(P))


def ear_examples():
    a = R(R(L(T)))
    b = R(R(L(S)))
    q = L(star(b, a))
    D2 = (None, 3, q)
    D1 = star(D2, star(a, a))
    p = ear_seed(3, evaluate(q)[0])
    assert p == states("LRUV", "LU", "LURV", "LURX", "LUVX", "LXRV", "RVUX")
    r = join(p, evaluate(star(a, a))[0])
    assert r == states("LURV", "LURX", "LUVX")
    for tree, gap, masked, m, n, d, count in [
            (D2, None, p, 17, 22, 3, 340), (D1, B, r, 27, 35, 5, 14688)]:
        base, x = evaluate(tree)
        assert base & accepted(gap) and not masked & accepted(gap)
        word = "B" + x + ("BA" if gap is None else "BAB")
        assert word.count("A") == m and word.count("B") == n
        assert sum(len(z)%2 == 0 for z in x.split("A")[1:-1]) == d
        cap = []
        assert emit(tree, 0, cap) == m-1
        faces = sphere(cap, word)
        adj, _ = verify_sphere(faces, m+n)
        cycles = count_cycles(adj, m, n)
        first = m+n-4
        star_b1 = [first, first+1, first+2, m-2]
        assert cycles == count and set(star_b1) == {i for i, f in enumerate(faces) if m+1 in f}
        square = list(zip(star_b1, star_b1[1:]+star_b1[:1]))
        assert all(count_cycles(adj, m, n, request) == 0 for request in combinations(square, 3))
        print("Fan ear:", d, "counted even gaps,", m+n, "sites,",
              cycles, "cycles, none with the star of b_1 consecutive")


def small():
    P, Q = "[[BA]B]", "([AB][BA])"
    T, S = f"({Q}{P})", f"({P}{Q})"
    X = f"(A(([AF](A{T}))([BA]{T})))"
    Y = f"(({S}[AB])(({S}A)[EA]))"
    expr, cap = X + Y, []
    k = i = 0

    def parse():
        nonlocal i, k
        token = expr[i]
        i += 1
        if token in "ABFE":
            k += token == "A"
            return {"A": A, "B": B, "F": F, "E": E}[token]
        lo, left_token = k, expr[i]
        p = parse()
        mid, right_token = k, expr[i]
        q = parse()
        assert expr[i] == {"(": ")", "[": "]"}[token]
        i += 1
        if token == "(":
            assert lo < mid < k
            cap.append((lo, mid, k))
            return fork(p, q)
        assert (left_token in "BFE") != (right_token in "BFE")
        return serial(p, q, "2" if left_token in "BFE" else "1")

    x, y = parse(), parse()
    assert i == len(expr) and k == 19
    assert x == states("RX", "VX", "LXRV") and y == states("LR", "RU", "LURX")
    assert not any(glue((p, q), "1X2X 1R2L 1V2U 1L2R") for p, q in product(x, y))
    word = "".join(c for c in expr if c in "ABFE")
    assert word == "AAFAABBABABBAABBABABBABABBAABBABABBAAEA"
    faces = sphere([tuple(c % k for c in f) for f in cap],
                   word.replace("F", "B").replace("E", "B"))
    adj, _ = verify_sphere(faces, 39)
    assert count_cycles(adj, 19, 20) == 0

    def check(spec, apex):
        path = []
        for run in spec.split():
            a, b = int(run.split(":")[0]), int(run.split(":")[-1])
            step = 1 if a <= b else -1
            path.extend(range(a, b+step, step))
        assert sorted(path) == [i for i, face in enumerate(faces) if apex not in face]
        assert all(y in adj[x] for x, y in zip(path, path[1:]))
        return len(path)

    assert check("4:7 3:0 39:35 8 16 15 73:71 14:12 70:62 11:9 61:40 17:34", None) == 74
    assert check("0:2 38:40 17 37 36 3 7:4 48:41 18:22 49 50 23:34 "
                 "72 71 14:12 70:62 11:9 61:51", 0) == 69
    print("39 sites: 74 triangles in order, 69 cones after deleting the star of a_0")


V = (None, 2, R(T))
LEFT = star(V, V)
RIGHT = star(P, star(star(Q, Q), star(None, None)))
W = star(LEFT, RIGHT)


def empty_block():
    a, x = evaluate(LEFT)
    b, y = evaluate(RIGHT)
    assert a == states("LR", "LU", "LURV", "LURX", "LUVX", "LV", "LX", "LXRU",
                       "LXRV", "LXUV", "RU", "RVUX", "RX", "UV", "UX", "VX")
    assert b == states("LURV", "LURX", "LUVX", "RX", "VX")
    # Local degree tests at the root and the rung before checking connectivity.
    choices = [(p, q) for p, q in product(a, b)
               if "X" in p+q and
               0 < sum(("R" in p, "L" in q)) == sum(("V" in p, "U" in q))]
    assert len(choices) == 22 and not join(a, b)
    w = x + "B" + y
    assert evaluate(W) == (states(), w)
    assert w.count("A") == 36 and w.count("B") == 47
    print("No state:", len(w), "annular nodes, final children", len(a), len(b))


def family(k, padding=0):
    """Build the spheres independently of their path states and inspect the cuts."""
    assert k >= 1 and padding >= 0
    t, e = divmod(padding, 2)
    m, n = 36*k+2+t, 48*k+3+t+e
    cap, copies = [], []
    word = "BA" + "B"*(1+e)
    block = evaluate(W)[1]
    for r in range(k):
        first = len(cap)
        assert emit(W, 1+36*r, cap) == 1+36*(r+1)
        part = set(range(first, len(cap)))
        assert len(part) == 35
        fan = m-2 + word.count("B")-1
        ring = m+n-4 + len(word)
        part.update(range(fan, fan+47))
        part.update(range(ring, ring+83))
        assert len(part) == 165
        copies.append(part)
        word += block + "B"
    for r in range(1, k):
        cap.append((1, 1+36*r, 1+36*(r+1)))
    for j in range(1+36*k, m-1):
        cap.append((1, j, j+1))
    cap.append((0, 1, m-1))
    word += "AB"*(t+1)
    assert word.count("A") == m and word.count("B") == n
    assert "AA" not in word+word and "BBB" not in word+word
    adj, nbr = verify_sphere(sphere(cap, word), m+n)
    assert nbr[m] == set(range(m+1, m+n)) | {0}
    assert count_cycles(adj, m, n) == 0
    assert all(len(nbr[i] & nbr[m]) >= 2 for i in range(1, m))
    assert len(set.union(*copies)) == 165*k
    for part in copies:
        ports = [u for u in part for v in adj[u] if v not in part]
        assert len(set(ports)) == len(ports) == 5
        assert sum(z < m-2 for z in ports) == 1
        assert sum(m-2 <= z < m+n-4 for z in ports) == 2
    print("Checked", k, "block" if k == 1 else "blocks",
          "on", m+n, "sites with", len(adj), "triangles")


if __name__ == "__main__":
    obstructions()
    ear_examples()
    small()
    empty_block()
    for k, padding in [(1, 0), (1, 1), (1, 81), (3, 243), (5, 0)]:
        family(k, padding)
    verify_families()
    verify_size()
    print("All checks passed.")
