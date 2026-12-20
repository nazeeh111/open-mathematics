"""Finite tests of the density correction and the integral rounding.

Use Python 3.11 or later and NumPy. Discrete thresholds and floating point
are used only to propose the bin of a cell. The Latin checks are integral.
"""
from itertools import product
from random import Random
import sys

import numpy as np

from flow import Flow, colour, perfect, slabs


def density(X, y, n, w):
    """Reflected logistic kernel and cumulative, with negligible tails."""
    assert w <= n/8
    kval = np.zeros_like(X)
    cdf = np.zeros_like(X)
    for j in range(-3, 4):
        for sign in [1, -1]:
            u = (sign*y-X+2*j*n)/w
            prob = 0.5+0.5*np.tanh(0.5*u)
            cdf += sign*prob
            t = np.exp(-abs(u))
            kval += t/(w*(1+t)**2)
    return kval, cdf


def corrected(X, m, w, y):
    """Eliminate the row potentials and fix the last column potential."""
    n, N = int(m.sum()), X.shape[1]
    k, F = density(X, y, n, w)
    A, B = k.sum(axis=1), m @ k
    r, c = F.sum(axis=1)-(N/n)*y, m @ F-y
    assert abs(m @ r-c.sum()) < 1.e-6
    Q = k.T*(m/A)
    L = np.diag(B)-Q @ k
    b = np.zeros(N)
    b[:-1] = np.linalg.solve(L[:-1, :-1], (c-Q @ r)[:-1])
    a = (r-k @ b)/A
    G = F-k*(a[:, None]+b[None, :])
    e = max(abs(G.sum(axis=1)-(N/n)*y).max(), abs(m @ G-y).max())
    assert e < 1.e-8, (w, y, e)
    return G


def sample(X, m, w, stride, rng, local=False):
    n = int(m.sum())
    U = rng.random(X.shape)
    lo = np.zeros_like(X)
    Y = np.full_like(X, -1)
    start = 0
    low = 1.
    for y in slabs(n, stride)[1:]:
        G = corrected(X, m, w, y) if y < n else np.ones_like(X)
        low = min(low, float((G-lo).min()))
        assert low >= -1.e-10, (w, y, low)
        if local:
            # For this finite probe, condition the first draw on landing
            # in its old bin within one rank of the old center.
            hit = (start <= X) & (X < y)
            assert ((G-lo)[hit] > 0).all()
            l = np.maximum(start, X[hit]-1)
            u = np.minimum(y, X[hit]+1)
            Y[hit] = l+(u-l)*U[hit]
        else:
            hit = (lo <= U) & (U < G)
            Y[hit] = start+(y-start)*(U[hit]-lo[hit])/(G[hit]-lo[hit])
        start, lo = y, G
    assert (Y >= 0).all() and (Y < n).all()
    return Y, low


def smooth_force(x):
    l = 2
    r = x*l % 1
    d = np.minimum(r, 1-r)
    t = np.minimum(1, d/.23)
    return np.where(r < .5, 1, -1)*l*(d-t*(6+t*(-9+4*t))/2)


def warp(X, weights, p):
    if not any(weights):
        return X
    a, b = np.zeros_like(X), np.ones_like(X)
    for _ in range(48):
        c = (a+b)/2
        right = c-weights[:, None]*smooth_force(c)/p < X
        a, b = np.where(right, c, a), np.where(right, b, c)
    y = (a+b)/2
    assert abs(y-weights[:, None]*smooth_force(y)/p-X).max() < 1.e-12
    return y


def make(s, B, primes, rng):
    n = B+4*sum(primes)
    R = (n+s-1)//s
    A = min(R//8, (min(primes)-1)//2)
    assert R <= B and 0 <= R-8*A <= A
    assert s == 5 and len(primes) == s-1
    assert all(all(p % j for j in range(2, p)) for p in primes)
    # pi(-2) has order four on the four possible velocities at s=5.
    permutations = [[1, 3, 4, 2], [1, 2, 4, 3]]
    q = sum(primes)//len(primes)
    weights = np.array([[q-primes[t.index(-2*v % s)] for v in t]
                        for t in [permutations[a % 2] for a in range(A)]])
    assert not weights.sum(axis=0).any() and not weights.sum(axis=1).any()
    assert not weights.any() or primes == [29, 29, 31, 31]
    rows = [(a, x, y, u) for a, x, y in product(range(A), range(3), range(3))
            if a < R-8*A or (x, y) != (0, 0) for u in range(s)][:n]
    assert len(rows) == n
    first = np.array(perfect(2*B+1))[np.arange(n)//s]
    first = np.argsort(np.argsort(first, axis=0, kind='stable'), axis=0)+.5
    panels = []
    for j, k in [(1, 0), (0, 1), (1, 1), (1, 2)]:
        keys = [(a, u, (x*k-y*j) % 3) for a, x, y, u in rows]
        labels, idx, m = np.unique(np.array(keys), axis=0, return_inverse=True, return_counts=True)
        assert m.sum() == n and m.max() <= 3
        idx = idx.reshape(-1)
        blocks = []
        for h, p in enumerate(primes):
            slopes = rng.permutation(np.arange(1, (p+1)//2))[:A]*rng.choice([-1, 1], A)
            z = rng.random(A)
            a, u, r = labels.T
            v = np.array([permutations[i % 2][h] for i in a])
            shifts = u*v/s + z[a] + r/3
            phase = (slopes[a, None]*np.arange(p)[None, :]/p+shifts[:, None]) % 1
            X = 2*np.minimum(phase, 1-phase)
            blocks.append(n*warp(X, weights[a, h], p))
        panels.append((np.hstack(blocks), m, idx))
    return first, panels


def route(X, width, seed):
    n = X.shape[0]
    cuts = slabs(n, 4*width)
    assert len(cuts) >= 3
    part = np.searchsorted(cuts, X, side="right")-1
    used = set()
    supply = 0
    for t in cuts[1:-1]:
        source, sink = 2*n, 2*n+1
        F = Flow(sink+1)
        arcs = []
        demands = np.r_[(X < t).sum(1)-t, t-(X < t).sum(0)]
        assert demands.sum() == 0
        needed = 0
        for j, d in enumerate(demands.tolist()):
            if d > 0:
                F.edge(source, j, d)
                needed += d
            if d < 0:
                F.edge(j, sink, -d)
        for i, j in np.argwhere((X >= t-width) & (X < t+width)).tolist():
            if X[i, j] < t:
                arcs.append((i, j, 1, F.edge(i, n+j, 1)))
            else:
                arcs.append((i, j, -1, F.edge(n+j, i, 1)))
        if F.send(source, sink) != needed:
            return None
        supply += needed
        for i, j, d, arc in arcs:
            if not arc[1]:
                assert (i, j) not in used
                part[i, j] += d
                used.add((i, j))
    rng = Random(seed)
    P = np.full((n, n), -1, dtype=np.int64)
    for k, (a, b) in enumerate(zip(cuts, cuts[1:])):
        edges = [tuple(x) for x in np.argwhere(part == k).tolist()]
        assert len(edges) == n*(b-a)
        for i, j, r in colour(n, edges, list(range(a, b)), rng):
            assert P[i, j] == -1
            P[i, j] = r
    assert abs(P+.5-X).max() <= 10*width
    return P, supply, len(used)


def verify(P):
    n = len(P)
    L = np.argsort(P, axis=1)
    check = np.arange(n)[None, :]
    for Q in [P, L]:
        for A in [Q, Q.T]:
            assert (np.sort(A, axis=1) == check).all()
    Z = np.argsort(L, axis=1)
    assert (P == Z).all()
    distances = np.concatenate([abs(Z[:i]-Z[i]).sum(axis=1) for i in range(1, n)])
    assert len(distances) == n*(n-1)//2 and not (distances % 2).any()
    assert 6*int(distances.sum()) == n*n*(n*n-1)
    return int(distances.min()), int(distances.max()), int(abs(3*distances-n*(n+1)).sum())


def run(B, ps, widths, stride, routing, seed):
    rng = np.random.default_rng(seed)
    first, panels = make(5, B, ps, rng)
    n = len(first)
    X = [first]
    for a, (T, m, idx) in enumerate(panels):
        for j, w in enumerate(widths):
            T, _ = sample(T, m, w, stride, rng, local=j+1 < len(widths))
        X.append(T[idx])
    X = np.hstack(X)
    out = route(X, routing, seed)
    if not out:
        raise ValueError('Flow fell short', n, routing)
    P, supply, moved = out
    print('n', n, 'last class', (n-1) % 5+1, 'w', routing, 'supply', supply,
          'moved', moved, 'min max 3I', *verify(P), flush=True)


if __name__ == '__main__':
    jobs = [(44, [11]*4, (9,), 6, 27, 71),
            (54, [13]*4, (9,), 6, 32, 30),
            (128, [29, 29, 31, 31], (48, 24), 16, 75, 75)]
    for i in sys.argv[1:] or range(len(jobs)):
        run(*jobs[int(i)])
