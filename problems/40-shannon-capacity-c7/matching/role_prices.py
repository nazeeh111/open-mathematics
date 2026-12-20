"""Analytic price derivatives and simplex optimization for refine_pools.

Logarithmic request prices, one role logit per pool, and the policy
probabilities are the free variables.  Eliminating the stationary prices
from the Hessian of the logarithmic score gives the Schur complement in
step().  This is a heuristic.  Only positive prices returned by a fresh
balance solve can become a trial, which still needs exact verification.
"""

import numpy as np
import pool_search as s
from scipy.linalg import eigh, solve
from scipy.sparse import coo_matrix


def arcs(t):
    n = t.n
    cnt = len(t.keys)
    return coo_matrix((np.ones(len(t.pos)), (t.val, t.pos % n)), shape=(cnt, n)).tocsr()


def mul(A, d):
    # Multiplication by a diagonal matrix on the left.
    return A.multiply(d[:, None]).tocsr()


def add(c, n):
    return coo_matrix(
        (np.ones(len(c)), (c, np.arange(len(c)))), shape=(n, len(c))
    ).tocsr()


class Derivatives:
    def __init__(self, m):
        self.m = m
        a = m.act
        b = m.blk
        # G counts multiplicities, including repeated use of one price.
        # W maps terms to probability variables. Group terms are fixed.
        self.G = arcs(a)
        ww = m.terms
        self.W = coo_matrix(
            ((ww >= 0).astype(float), (np.arange(len(ww)), ww.clip(0))),
            shape=(len(ww), len(m.p0)),
        ).tocsr()
        self.V = add(a.keys, a.size)
        self.H = add(b.keys, b.size)
        assert len(b.columns) == 2
        self.i, self.j = b.columns
        self.n = m.n
        self.N = m.n * 3 // 2
        self.K = b.n

    def get(self, x, u, w):
        m, n = self.m, self.n
        m.act.weights = m.val
        z = m.act.values(np.r_[x, u])
        terms = z * w[m.terms]
        v = self.V @ terms
        v1 = np.r_[v, 1.0]
        b = m.blk
        h = self.H @ (b.weights * v1[self.i] * v1[self.j])
        R = np.roll(h, 5)
        score = h[:5] @ h[5:]

        def block(i, j):
            return coo_matrix(
                (b.weights * v1[j], (b.keys, i)), shape=(10, self.K + 1)
            ).toarray()[:, :-1]

        # Derivatives of log (h_left . h_right) in the physical
        # policy values. The sentinel in the last column is constant.
        L = block(self.i, self.j) + block(self.j, self.i)
        dv = (R @ L) / score
        H = L.T @ np.roll(L, 5, axis=0)
        B = coo_matrix(
            (b.weights * R[b.keys], (self.i, self.j)), shape=(self.K + 1, self.K + 1)
        ).toarray()[:-1, :-1]
        A = (H + B + B.T) / score - np.outer(dv, dv)
        J = np.hstack(
            [
                (self.V @ mul(self.G, terms)).toarray(),
                (self.V @ mul(self.W, z)).toarray(),
            ]
        )
        grad = dv @ J
        Hess = J.T @ A @ J
        ge = dv[m.act.keys]
        Hess[: 2 * n, : 2 * n] += (self.G.T @ mul(self.G, terms * ge)).toarray()
        cross = (self.G.T @ mul(self.W, z * ge)).toarray()
        Hess[: 2 * n, 2 * n :] += cross
        Hess[2 * n :, : 2 * n] += cross.T
        # Role logits and logarithmic request prices.
        q = n // 2
        N = self.N
        P = np.zeros((len(grad), len(grad) - q))
        P[:n, :n] = np.eye(n)
        P[n : 2 * n, :n] = -np.eye(n)
        p = (x * u)[1::2]
        P[n : 2 * n : 2, n:N] = np.diag(-p)
        P[n + 1 : 2 * n : 2, n:N] = np.diag(1 - p)
        P[2 * n :, N:] = np.eye(len(w))
        g = grad @ P
        A = P.T @ Hess @ P
        A[n:N, n:N] -= np.diag(
            p * (1 - p) * (grad[n : 2 * n : 2] + grad[n + 1 : 2 * n : 2])
        )
        return score, g, (A + A.T) * 0.5

    def expr(self, x, u):
        prob = x * u
        return np.r_[np.log(x), np.log(prob[1::2] / prob[::2])]

    def prices(self, v):
        x = np.exp(v[: self.n])
        p = 1 / (1 + np.exp(-v[self.n :]))
        return x, np.column_stack([1 - p, p]).ravel() / x

    def verify(self, x, u, w):
        S, G, H = self.get(x, u, w)
        n = self.n
        t, b, d, g = self.m.data3(x, u, w)
        print(
            "analytic value",
            S,
            "score diff",
            abs(t - S),
            "worst price residual",
            max(abs(G[: self.N])),
            flush=True,
        )
        assert abs(S - t) < 2e-13
        assert max(abs(G[:n] - (d - b))) < 1e-11
        assert (
            max(abs(G[n : self.N] - (b[1::2] - (b[::2] + b[1::2]) * (x * u)[1::2])))
            < 1e-11
        )
        assert max(abs(G[self.N :] - g)) < 1e-11
        rng = np.random.default_rng(325885)
        v = self.expr(x, u)
        for ix in range(6):
            direction = rng.normal(size=len(G))
            direction[-1] = 0.0
            h = 1.4e-5

            def vary(h, direction=direction):
                return self.get(
                    *self.prices(v + h * direction[: self.N]),
                    w + h * direction[self.N :],
                )

            a, ga, _ = vary(h)
            c, gc, _ = vary(-h)
            err1 = abs((np.log(a) - np.log(c)) / (2 * h) - G @ direction)
            err2 = max(abs((ga - gc) / (2 * h) - H @ direction))
            print("difference test", ix, err1, err2, flush=True)
            assert max(err1, err2) < 1.0e-8


def boxqp(w, P, H, g, ridge):
    # Convex minimization with inequalities w + P y >= 0.
    A = -H.copy()
    lam, Q = eigh(A)
    scale = max(1e-13, ridge)
    lam = np.maximum(lam, scale)
    inv = (Q / lam) @ Q.T
    inv = 0.5 * (inv + inv.T)
    y0 = inv @ g
    y = np.zeros_like(g)
    active = []
    for iteration in range(8 * len(y) + 10):
        if active:
            b = P[active, :]
            R = b @ inv
            mat = R @ b.T
            f = solve(mat, -w[active] - b @ y0, assume_a="sym")
            end = y0 + R.T @ f
        else:
            end = y0
        target = w + P @ end
        if active:
            target[active] = 0
        wrong = np.flatnonzero(target < -2e-10)
        if len(wrong):
            now = np.maximum(0, w + P @ y)
            steps = now[wrong] / (now[wrong] - target[wrong])
            p = np.argmin(steps)
            y = y + (end - y) * steps[p]
            assert wrong[p] not in active
            active.append(wrong[p])
        elif active and f.min() < -1.0e-14:
            y = end
            active.pop(int(f.argmin()))
        else:
            return end
    raise ArithmeticError("slow active set")


def step(m, check=False):
    mix = s.Mix(m.menu)
    w = mix.p0.copy()
    der = Derivatives(mix)
    N = der.N
    if check:
        der.verify(m.x, m.u, w)
    val, g, H = der.get(m.x, m.u, w)
    assert abs(val - m.value) < 1.0e-12
    z = der.expr(m.x, m.u)
    selection = []
    for ids in mix.groups:
        if len(ids) > 1 and min(g[N + ids]) > 1.0e-15:
            j = ids[np.argmax(w[ids])]
            selection.extend((i, j) for i in ids if i != j)
    dim = len(selection)
    if not dim:
        return m
    P = np.zeros((len(w), dim))
    for h, (i, j) in enumerate(selection):
        P[i, h] = 1.0
        P[j, h] = -1.0
    B = H[:N, N:] @ P
    # Price derivatives from implicit differentiation. The linear
    # directions sum to zero on each policy simplex.
    K = -solve(H[:N, :N], B, assume_a="sym")
    Q = P.T @ H[N:, N:] @ P + B.T @ K
    Q = 0.5 * (Q + Q.T)
    p = P.T @ g[N:]
    ls = eigh(Q, eigvals_only=True)
    print(
        "directions",
        dim,
        "slopes",
        float(abs(p).max()),
        "eigen",
        ls.min(),
        ls.max(),
        "positive",
        sum(ls > 1.0e-13),
        flush=True,
    )
    if max(abs(p)) < 5e-16 and ls.max() < 1e-14:
        return m
    for ridge in (1.0e-12, 1.0e-10, 1.0e-8):
        try:
            y = boxqp(w, P, Q, p, ridge)
        except (ArithmeticError, np.linalg.LinAlgError, AssertionError) as exc:
            print("qp", exc, flush=True)
            continue
        v = K @ y
        if max(abs(v)) > 0.35:
            scale = 0.35 / max(abs(v))
            v *= scale
            y *= scale
        if p @ y < 2.0e-15:
            continue
        for scale in (1.0, 0.75, 0.3, 0.1, 0.025):
            nextw = w + scale * (P @ y)
            if min(nextw) < -1.0e-5:
                continue
            nextw[nextw < 1e-10] = 0.0
            for group in mix.groups:
                nextw[group] /= nextw[group].sum()
            gain = scale * (p @ y + 0.5 * scale * y @ Q @ y)
            if gain < 2e-15:
                continue
            guess = der.prices(z + scale * v)
            try:
                q = s.balanced(mix.reduced(nextw), *guess)
            except (ArithmeticError, ValueError, AssertionError) as exc:
                print("price rejection", str(exc)[:72], flush=True)
                continue
            print("compare", ridge, scale, gain, q.value - m.value, flush=True)
            if q.value > m.value + 2e-15:
                return q
    return m
