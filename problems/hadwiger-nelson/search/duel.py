"""Cut generation for a radial pair-correlation relaxation.

This is a discovery program. LP solutions have a finite frequency list and
the separating oracle has a finite budget. Neither yields a proof about
all colourings. See ../proportions.md for the exact inequalities.
"""
from itertools import combinations_with_replacement
import argparse
import pathcuts
import json

import numpy as np
from scipy.optimize import linprog
from scipy.special import j0, j1, jn_zeros

KAPPA = float(jn_zeros(1, 1)[0])


def spectrum():
    # Last column is escape mass (zero off the diagonal).
    t = np.unique(np.r_[0, KAPPA, np.arange(.25, 20, .25),
                         np.arange(20, 80, .5), np.geomspace(81, 2000, 60),
                         jn_zeros(1, 24)])
    return np.r_[t, 0.]


def evaluation(r, t):
    r = np.asarray(r)
    a = j0(r[..., None]*t)
    a[..., -1] = (r == 0)
    return a


def base(t):
    # Two-point positivity, triangle inequalities, and a forbidden unit edge.
    r = np.unique(np.r_[np.arange(.02, 4, .02), np.linspace(4, 24, 61),
                         1+np.geomspace(1e-5, .3, 30), 1-np.geomspace(1e-5, .3, 30)])
    rows = [evaluation(r, t)]
    for x in [1e-3, .005, .02, .05, .10, .2, .4, .6, .8, 1., 1.25]:
        # 1 - p(x) - p(r) + p(x+r) >= 0. The constant is encoded
        # by the all-ones row, as the masses sum to one.
        a = evaluation(x, t)
        b = evaluation(r, t)
        c = evaluation(r+x, t)
        rows.extend([1-a-b+c, 1-a-c+b, 1-b-c+a])
    return np.vstack(rows)


def integer_profiles():
    # Strictly positive integers. The bound is tight for disjoint supports
    # of sizes k_i or k_i-1 that partition six labels.
    for m in range(2, 5):
        for k in combinations_with_replacement(range(1, 7), m):
            if 6 < sum(k) < 6+m:
                yield np.array(k, dtype=float)


def rhs(k):
    return 2*k.sum()-6-len(k)


def matrix(k):
    return np.outer(k, k)-np.diag(k)


def kernel_library(t):
    # Each basis vector is the characteristic function of a ring measure.
    # 0+ denotes shrinking non-atomic rings (a limit taken after averaging).
    radii = np.unique(np.r_[np.geomspace(.0001, .1, 12), np.arange(.1, 2, .025),
                              np.arange(2, 3.01, .1), 1., np.sqrt(3)])
    radii = np.unique(radii.round(10))
    L = j0(np.outer(np.r_[0., 0., radii], t))
    L[1:, -1] = 0
    return np.array(['atom', '0+'] + [str(r) for r in radii]), L


def find_cuts(t, mu, rng, seeds):
    names, L = kernel_library(t)
    gram = (L*mu) @ L.T
    diagonal = np.diag(gram)
    n = len(L)
    results = []
    for k in integer_profiles():
        Q = matrix(k)
        m = len(k)
        # Conditional gradient on each probability simplex. Its one-coordinate
        # objective is quadratic with nonnegative curvature.
        initial = rng.integers(n, size=(seeds, m))
        for j in range(m):
            initial[j, :] = np.argmin(gram[1])
            initial[j, j] = 1
        w = np.eye(n)[initial]
        gw = gram[initial]
        for step in range(22):
            i = step % m
            grad = np.einsum('j,sjn->sn', Q[i], gw)
            best = np.argmin(grad, axis=1)
            v = w[:, i]
            gv = gw[:, i]
            ix = np.arange(seeds)
            lin = grad[ix, best] - np.einsum('sn,sn->s', grad, v)
            quad = Q[i, i] * (diagonal[best] - 2*gv[ix, best]
                               + np.einsum('sn,sn->s', v, gv))
            alpha = np.clip(-lin/np.maximum(quad, 1e-15), 0., 1.)
            v *= (1-alpha[:, None])
            v[ix, best] += alpha
            gv *= (1-alpha[:, None])
            gv += alpha[:, None]*gram[best]
        score = np.einsum('ij,sin,sjn->s', Q, w, gw)-rhs(k)
        v = w[np.argmin(score)]
        F = v @ L
        row = np.einsum('ik,ij,jk->k', F, Q, F)-rhs(k)
        value = float(row@mu)
        assert abs(value-min(score)) < 1e-8
        if value < -1e-7:
            mix = [{names[j]: float(r[j]) for j in np.nonzero(r)[0]} for r in v]
            results.append((value, row, dict(k=k.astype(int).tolist(), kernels=mix,
                                             margin=value)))
    return sorted(results, key=lambda x:x[0])


def run(seed=158, rounds=32, target="escape"):
    t = spectrum()
    rng = np.random.default_rng(seed)
    objective = np.zeros_like(t)
    idx = np.argmin(abs(t-KAPPA))
    objective[-1 if target=="escape" else idx] = -1
    # No escape-mass contribution at a positive distance or its derivative.
    eq = np.array([np.ones_like(t), evaluation(1., t), t*j1(t)])
    bounds = [(1/6, 1)] + [(0, 1)]*(len(t)-1)
    baseline = base(t)
    learned = []
    history = []
    for iteration in range(rounds):
        rows = np.vstack([baseline, *learned])
        res = linprog(objective, -rows, np.zeros(len(rows)), eq, [1, 0, 0],
                      bounds=bounds, method='highs',
                      options={'primal_feasibility_tolerance': 1e-9})
        if not res.success:
            return dict(status='finite solver stopped', message=res.message, history=history)
        mu = res.x
        residual = float(min(rows@mu))
        assert residual >= -2e-7 and np.min(mu) >= -1e-8
        cuts = find_cuts(t, mu, rng, 18)
        if iteration > 0 or not cuts:
            cuts.extend(pathcuts.cuts(t, mu))
            cuts.sort(key=lambda x:x[0])
        report = dict(round=iteration, kappa_mass=float(mu[idx]),
                      atom0=float(mu[0]), escape=float(mu[-1]),
                      min_old_cut=residual, added=len(cuts))
        if cuts:
            report['worst'] = cuts[0][2]
        history.append(report)
        if not cuts:
            break
        learned.extend(r for _, r, _ in cuts)
    candidate = [['escape' if i==len(t)-1 else float(t[i]), float(x)]
                 for i, x in enumerate(mu) if x>1e-10]
    return dict(status='numerical relaxation only', seed=seed, target=target, frequencies=len(t),
                baseline_rows=len(baseline), history=history, last_spectrum=candidate)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--seed', type=int, default=158)
    p.add_argument('--rounds', type=int, default=32)
    p.add_argument("--target", choices=["escape", "kappa"], default="escape")
    args = p.parse_args()
    if args.rounds < 1:
        p.error('at least one round required')
    print(json.dumps(run(args.seed, args.rounds, args.target), indent=2))
