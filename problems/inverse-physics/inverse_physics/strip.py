"""Recover a passive boundary conductance matrix using a two-terminal meter.

Switch a known series resistance on one contiguous interval in an ordered
list of sites, all of the positive terminal first. Power is measured at unit
total current. The finite proof requires strictly signed contact currents and
nonpositive off-diagonal entries of the underlying Laplacian. Floating point
recovery is a diagnostic, not a certificate of these assumptions.
"""

from math import sqrt

import numpy as np


def menu(n, split):
    """Return the dimension-optimal fixed masks, half-open, with None = no strip."""
    if type(n) is not int or type(split) is not int or not 0 < split < n:
        raise ValueError("two nonempty consecutive terminal groups are required")
    rows = [None]
    for length in range(1, n + 1):
        for i in range(n - length + 1):
            j = i + length
            if j <= split:
                if (i, j) != (0, split):
                    rows.append((i, j))
            elif i >= split:
                if (i, j) != (split, n):
                    rows.append((i, j))
            elif i > 0 and j < n:
                rows.append((i, j))
    assert len(rows) == n * (n - 1) // 2
    return rows


def _balance(s):
    # Positive minimizer of y^T S y/2 - sum log(y_i).
    # For noiseless Stieltjes input the Newton iterates from one increase.
    y = np.ones(len(s))
    for _ in range(90):
        g = s @ y - 1 / y
        if np.linalg.norm(g, np.inf) < 3.0e-13:
            return y
        step = np.linalg.solve(s + np.diag(y**-2), g)
        alpha = min(1.0, 0.95 / max(1.0e-14, max(step / y)))
        y -= alpha * step
    raise ValueError("unresolved diagonal scaling")


def _pair(left, right, both, sign):
    if not min(left, right) > 0 or not both > max(left, right):
        raise ValueError("switch increments violate strict passivity")
    k = sign * (left + right - both) / (sqrt(left * right) + sqrt((both - left) * (both - right)))
    if abs(k) >= 1:
        raise ValueError("singular conditional resistance")
    return k


def _undo(s, i, j):
    if j == i + 1:
        return 0.0, 1.0
    cols = np.array([i, j])
    middle = s[i + 1 : j, i + 1 : j]
    rows = s[cols, i + 1 : j]
    proj = rows @ np.linalg.solve(middle, rows.T)
    diag = 1 - np.diag(proj)
    if min(diag) <= 0:
        raise ValueError("nonpositive Schur complement")
    return proj[0, 1], sqrt(diag[0] * diag[1])


def _finish(group, signal, a):
    if len(group) == 1:
        return np.array([a**-0.5])
    center, radius = _undo(group, 0, len(group) - 1)
    lo, hi = center - radius, 0.0
    if not lo < 0 or np.any(group - np.eye(len(group)) > 5.0e-11):
        raise ValueError("within-terminal coupling violates passivity")

    def trial(t):
        group[0, -1] = group[-1, 0] = t
        v = _balance(group) / sqrt(a)
        return float(np.dot(v, np.abs(signal))), v

    if trial(0.0)[0] > 1 + 5.0e-11:
        raise ValueError("inconsistent terminal currents")
    for _ in range(64):
        t = (lo + hi) / 2
        mass, v = trial(t)
        if abs(mass - 1) < 5.0e-14:
            return v
        if mass < 1:
            hi = t
        else:
            lo = t
    if abs(mass - 1) > 1.0e-9:
        raise ValueError("unresolved current normalization")
    return v


def recover(n, split, addition, powers, *, strict=True):
    """Infer the baseline map at all individual contact sites.

    Input readings are in the order of menu(n,split). The output matrix
    maps individual potentials to currents and includes the baseline contacts.
    Strict mode rejects nonpassive completions in the nominal floating model.
    """
    masks = menu(n, split)
    powers = np.asarray(powers, float)
    a = float(addition)
    if (
        powers.shape != (len(masks),)
        or not np.all(np.isfinite(powers))
        or min(powers) <= 0
        or not (np.isfinite(a) and a > 0)
    ):
        raise ValueError("need a positive step and one positive power per mask")
    data = dict(zip(masks, powers))
    p = data[None]
    s = np.eye(n)
    r = np.zeros(n)
    r[:split] = sqrt(a) if split == 1 else 0.0
    r[split:] = -sqrt(a) if n - split == 1 else 0.0
    for i, k in masks[1:]:
        j = k - 1
        if i == j:
            if data[i, k] <= p:
                raise ValueError("nonpositive sensitivity")
            r[i] = (1 if i < split else -1) * sqrt(data[i, k] - p)
        else:
            base = data[i + 1, j] if j > i + 1 else p
            x, y, z = data[i, j] - base, data[i + 1, k] - base, data[i, k] - base
            corr = _pair(x, y, z, -1 if i < split <= j else 1)
            center, radius = _undo(s, i, j)
            s[i, j] = s[j, i] = center + radius * corr
    v = np.r_[_finish(s[:split, :split], r[:split], a), _finish(s[split:, split:], r[split:], a)]
    current = r * v
    # C kills both group indicators. Compute diagonals by row sums,
    # avoiding cancellation of two terms of order 1/a.
    if split == 1:
        current[0] = 1.0
    if n - split == 1:
        current[-1] = -1.0
    c = (s - np.eye(n)) * v[:, None] * v[None, :]
    for block in (c[:split, :split], c[split:, split:]):
        np.fill_diagonal(block, -block.sum(axis=1))

    # The omitted cross entries form a spanning tree in the bipartite graph.
    cross = c[:split, split:]
    cross[1:, -1] = -cross[1:, :-1].sum(axis=1)
    cross[0, :-1] = -cross[1:, :-1].sum(axis=0)
    cross[0, -1] = -cross[0, :-1].sum()
    c[split:, :split] = cross.T
    G = c + np.outer(current, current) / p
    if not np.isfinite(G).all():
        raise ValueError("nonfinite completion")
    scale = max(1.0, np.linalg.norm(G, 2))
    if strict and (
        np.max(G - np.diag(np.diag(G))) > 1.0e-9 * scale
        or np.linalg.eigvalsh(G)[1] <= 1.0e-12 * scale
        or np.linalg.norm(G.sum(axis=1)) > 1.0e-8 * scale
    ):
        raise ValueError("data have no reliable passive completion")
    return G, current


def forward(G, split, addition):
    """Generate ideal two-terminal powers from a site conductance."""
    G = np.asarray(G, float)
    n = len(G)
    if (
        G.shape != (n, n)
        or not np.all(np.isfinite(G))
        or not np.isfinite(addition)
        or addition <= 0
    ):
        raise ValueError("invalid conductance matrix or addition")
    t = (np.arange(n) < split).astype(float)
    output = []
    for interval in menu(n, split):
        mask = np.zeros(n)
        if interval:
            i, j = interval
            mask[i:j] = addition
        currents = np.linalg.solve(np.eye(n) + G * mask[None, :], G @ t)
        if np.any(currents * (2 * t - 1) <= 0):
            raise ValueError("strict contact polarity required")
        output.append(float(1 / (t @ currents)))
    return np.array(output)
