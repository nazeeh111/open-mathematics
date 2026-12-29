#!/usr/bin/env python3
"""Check all residue classes of the two constructions with corners on the rim."""
from itertools import combinations
from check import GAP, check_sphere, consecutive, dual, distances, edge, frame, patch, rename, split, triangle


def antiprism(n):
    m = (n-2)//2
    X = [f"x{i}" for i in range(m)]
    Y = [f"y{i}" for i in range(m)]
    F = set()
    for (x, y), (u, v) in zip(consecutive(X), consecutive(Y)):
        F.update((triangle("a", x, y), triangle(x, y, u),
                  triangle(y, u, v), triangle("t", u, v)))
    if n % 2:
        split(F, set(), set(), "t", Y[-1], Y[2], Y[0], "s")
    return rename(F, {X[0]: "b", X[1]: "c", Y[0]: "p"})


def double(n):
    d = (n+2)//3
    h = d//2
    k = d-2-h
    assert min(h, k) >= 3
    F = patch(h, "X", False, False)[0]
    other = patch(k, "Y", False, False)[0]
    _, _, r, M, l = frame('X', h)
    _, _, R, N, L = frame('Y', k)
    F |= rename(other, {"b":"a", "c":"b", R:r, L:l})
    F.update((triangle(r, M, N), triangle(l, M, N)))
    if n > 3*d-2:
        split(F, set(), set(), M, r, frame('X', h-1)[4], N, "s")
    if n > 3*d-1:
        split(F, set(), set(), N, r, frame('Y', k-1)[4], M, "t")
    return rename(F, {"Xw":"c", "Xd":"p"})


def verify(n, k):
    F = antiprism(n) if k == 1 else double(n)
    G = check_sphere(F)
    assert len(G) == n and GAP in F
    centers = GAP - G["p"]
    d = (n-2)//2 if k == 1 else (n+2)//3
    assert len(centers) == k and all(len(G[v]) == d for v in centers)
    D = {t for t in F if "p" not in t}
    dist = distances(dual(D), GAP)
    assert all(max(dist[f] for f in D if v in f) == d//2 for v in centers)


if __name__ == "__main__":
    for n in range(33, 101):
        for k in (1, 2):
            verify(n, k)
    print("Rim examples checked at all 68 orders from 33 to 100, for one and two interior corners.")
