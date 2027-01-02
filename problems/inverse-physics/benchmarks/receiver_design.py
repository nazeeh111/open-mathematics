"""Floating search for the 64 planar scattering obstacles.

Run python -m benchmarks.receiver_design PATH with a new output file.
Last digits are platform dependent. Certify any new integer file with
proofs/receivers.py before using it. The archive contains the proof input.
"""

import argparse
import json
from functools import lru_cache
from math import pi
from pathlib import Path

import numpy as np
from scipy.linalg import solve
from scipy.special import hankel1


def derivative(s, m, first=1, cut=None):
    """Real radial cosine and sine coefficients to far-field Fourier coefficients."""
    n = cut or int(2 * s + 65)
    l = np.arange(-n, n + 1)

    def q(l):
        return (-2j / pi) * 1j ** abs(l) / hankel1(abs(l), s)

    orders = np.arange(first, m + 1)
    plus = q(l[:, None] - orders)
    minus = q(l[:, None] + orders)
    kernel = np.stack(((plus + minus) / 2, (plus - minus) / (2j)), axis=-1).reshape(len(l), -1)
    raw = -np.sqrt(2 / (pi * s)) * np.exp(-1j * pi / 4) * (-1j) ** abs(l) / hankel1(abs(l), s)
    return l, raw[:, None] * kernel


@lru_cache(3)
def matrix(s, orders, first, nout):
    l, K = derivative(s, orders, first)
    theta = np.arange(nout) * 2 * pi / nout
    T = np.exp(1j * theta[:, None] * l) @ K
    return theta, T, (T.conj().T @ T).real / nout


def pulse(s, m, num, first=2, nout=2048, edge=1.5, stretch=0.0, pen=5000, reg=1, cut=0.40):
    """Maximize concentration in short arcs with a regularized inverse.

    The real and imaginary parts at a target form a rank-two numerator.
    Invert the common penalty once. Excluding an arc from its penalty
    takes a small Woodbury correction per target.
    """
    theta, T, C = matrix(s, m, first, nout)
    regs = (np.arange(first, m + 1) / s) ** 2
    W = reg * np.diag(np.repeat(1 + regs**2, 2))
    P = solve(C * (1 + pen) + W, np.eye(len(C)), assume_a="pos")
    U = np.ascontiguousarray(np.stack((T.real, T.imag), axis=1).reshape(-1, len(C)))
    V = (P @ U.T).T
    # widen near-forward cells while preserving the period.
    q = np.arange(num)
    Z = 1 + stretch * (np.exp(-q / 3) + np.exp(-(num - 1 - q) / 3))
    weights = np.cumsum(Z) - Z * 0.5 + (edge - 0.5)
    gap = 2 * pi / (np.sum(Z) + 2 * (edge - 0.5))
    slots = np.round(weights * gap / (2 * pi) * nout).astype(int)
    out = []
    for j, r in enumerate(slots):
        L = U[2 * r : 2 * r + 2]
        g = V[2 * r : 2 * r + 2]
        if pen:
            rows = np.flatnonzero(np.repeat(np.abs(theta - theta[r]) < gap * Z[j] * cut, 2))
            u, v = U[rows], V[rows]
            small = (nout / pen) * np.eye(len(u)) - u @ v.T
            g = g + solve(small, u @ g.T, assume_a="pos").T @ v
        a = np.linalg.eigh(L @ g.T)[1][:, -1] @ g
        e = T[r] @ a
        out.append(a / abs(e) * (1 if e.real >= 0 else -1))
    out = np.array(out)
    F = T @ out.T
    return out, F.T, slots


def quality(F, T):
    n = len(F)
    c = abs(F[:, :]).argmax(axis=0)
    a = np.concatenate((np.zeros((1, F.shape[1])), np.cumsum(F, axis=0)))
    radius = np.zeros(F.shape[1])
    sep = []
    for j in range(n):
        ix = np.flatnonzero(c == j)
        for group in (a[: j + 1, ix], a[j + 1 :, ix]):
            radius[ix] = np.maximum(
                radius[ix], 0.5 * np.hypot(np.ptp(group.real, axis=0), np.ptp(group.imag, axis=0))
            )
        sep.append(abs(a[: j + 1, None, T[j]] - a[None, j + 1 :, T[j]]).min())
    return radius.max(), min(sep), c[radius.argmax()], np.argmin(sep), abs(a).max()


def trial(s, N, v, j=12):
    """Reduce the outgoing trace residual by nine near-identity updates."""
    L = np.arange(-N, N + 1)
    n = np.abs(L)
    H = hankel1(n, s)
    normal = -2j / pi * (1j**n) / H
    beta = n - s * hankel1(n + 1, s) / H
    far = -0j + np.sqrt(2 / (pi * s)) * np.exp(-1j * pi / 4) * (-1j) ** n / H
    f = np.zeros_like(normal)

    def evaluate(f):
        u = [f, normal + beta * f]
        for i in range(j - 1):
            u.append(
                -(
                    2 * (i + 1) * (2 * i + 1) * u[i + 1]
                    + (4 * i * i + s * s - n * n) * u[i]
                    + (2 * s * s * u[i - 1] if i else 0)
                )
                / ((i + 1) * (i + 2))
            )
        out = u[-1].copy()
        for prev in reversed(u[:-1]):
            out = np.convolve(out, v)
            mid = len(out) // 2
            out[mid - N : mid + N + 1] += prev
        return out

    for _ in range(9):
        b = evaluate(f)
        o = len(b) // 2
        f = f - b[o - N : o + N + 1]
    return f, np.sum(np.abs(evaluate(f))), far * f


def solve_set(path, s, m, N, scale, num=64, edge=0.9, stretch=1, reg=2, nout=2048):
    W, F, T = pulse(s, m, num - 1, nout=nout, edge=edge, stretch=stretch, reg=reg)
    # Add one localized change at each step in the ordering, then translate
    # all coefficient vectors together to reduce the curvature cost.
    hs = np.vstack((np.zeros(W.shape[1]), np.cumsum(W, axis=0)))
    hs -= 0.45 * (hs.max(axis=0) + hs.min(axis=0))
    vals = np.linalg.norm(hs.reshape(num, -1, 2), axis=2)
    conv = (vals @ (np.arange(2, m + 1) ** 2 + 2)).max()
    vr = np.zeros((num, m + 1), complex)
    vr[:, 2:] = (hs[:, ::2] - 1j * hs[:, 1::2]) / 2
    vr = np.hstack([vr[:, 1:][:, ::-1].conj(), vr])
    print("base", s, m, N, scale, num, conv, vals.sum(axis=1).max(), quality(F, T), flush=True)
    walls = []
    traces = []
    fields = []
    res = []
    for i, v in enumerate(vr):
        z = [[round(float(t.real) * 1e16), round(float(t.imag) * 1e16)] for t in v / scale]
        walls.append(z)
        q = np.array([complex(x, y) * 1e-16 for x, y in z])
        f, r, a = trial(s, N, q)
        traces.append([[round(float(t.real) * 1e21), round(float(t.imag) * 1e21)] for t in f])
        fields.append(a * scale)
        res.append(r)
        if i % 8 == 7:
            print("done", i + 1, "error est", max(res) * scale * 130, flush=True)
    fields = np.array(fields)
    M = 8192
    X = np.zeros((num, M), complex)
    X[:, np.arange(-N, N + 1)] = fields
    A = np.fft.ifft(X) * M
    hits = T * (M // nout)
    print(
        "norm",
        np.abs(fields).sum(axis=1).max(),
        "total",
        quality(np.diff(A, axis=0), hits),
        "err",
        max(res) * scale * 130,
        "bend",
        ((np.arange(-N, N + 1) ** 2) @ np.abs(fields).T).max() * (2 * pi / M) ** 2 / 8,
        flush=True,
    )
    data = dict(
        k=s,
        m=m,
        N=N,
        wall_scale=10**16,
        trace_scale=10**21,
        normalization=scale,
        resolution=4096,
        targets=(hits // 2).tolist(),
        walls=walls,
        traces=traces,
        specification=dict(reg=reg, pen=5000, edge=edge, stretch=stretch, samples=nout),
    )
    with open(path, "x") as f:
        json.dump(data, f, separators=(",", ":"))
        f.write("\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    if args.output.exists():
        p.error("pick a new output file")
    solve_set(args.output, 120, 224, 550, 600000)
