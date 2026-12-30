"""Paired four-dimensional numerical experiment. No physical data or training.

Pass --trials, --batch and --seed to repeat at another scale. The reported
paired uncertainty is the sample standard deviation of squared-error
differences divided by sqrt(trials). It is descriptive, not a guarantee.
"""
import argparse
import csv
from itertools import combinations, product
from pathlib import Path
import sys
import numpy as np

from check_equalize import audit, baseline, check, read

HERE = Path(__file__).resolve().parent
CASES = ("random-4", "free-4", "fourier-4")
LABELS = ("unit first", "Euclidean weights", "sum weights")
METHODS = ("least squares", "sum two steps", "trim one")
SETTINGS = (("single", 0.0001, 0.), ("single", 0.05, 0.),
            ("background", 0., 0.002), ("mixed", 0.25, 0.002))


def designs(key):
    record = read(HERE/"weights"/(key+".json"))
    unit = read(HERE.parent/"orbits/unit"/(key+".json"))
    rival = read(HERE.parent/"orbits/scale"/(key+".json"))
    audit(record, unit["rows"], digits=12)
    A = record["rows"]
    check(A == rival["rows"], "comparison labels")
    for w in (baseline(A), rival["weights"], record["weights"]):
        X = np.asarray(A, dtype=float)*np.sqrt(np.array([t/max(w) for t in w]))[:, None]
        u, _, vh = np.linalg.svd(X, full_matrices=False)
        Q = u@vh
        B = Q/np.linalg.norm(Q, axis=1).max()
        check(np.allclose(Q.T@Q, np.eye(4), rtol=0, atol=1.e-12), "Parseval error")
        yield B


def signs(d):
    return np.array([[1, *x] for x in product([1, -1], repeat=d-1)], dtype=float)


class Fits:
    """The observations in this experiment are nonnegative."""

    def __init__(self, A):
        self.A = A
        self.n, self.m = A.shape
        self.rows = np.array(list(combinations(range(self.n), self.m)))
        self.inv = np.linalg.inv(A[self.rows])
        self.s = signs(self.m)
        self.ls = signs(self.n)[:, None, :] * np.linalg.pinv(A)[None, :, :]

    def solve(self, y):
        A = self.A
        n, m = self.n, self.m
        count = len(y)
        check(y.shape == (count, n) and np.all(y >= 0), "observations")
        # With nonnegative data a global least-squares solution is obtained
        # by minimizing over all signed observations followed by projection.
        candidates = (y @ self.ls.reshape(-1, n).T).reshape(count, -1, m)
        errors = np.abs(candidates@A.T)-y[:, None, :]
        err = np.sum(errors**2, axis=2)
        ids = np.arange(count)
        least = candidates[ids, err.argmin(axis=1)]
        # Fit each signed interpolation block and evaluate all seven rows.
        rhs = y[:, self.rows, None]*self.s.T
        candidates = np.swapaxes(self.inv@rhs, 2, 3).reshape(count, -1, m)
        loss = np.abs(np.abs(candidates@A.T)-y[:, None, :])
        total = loss.sum(axis=2)
        # The two objectives coincide on some data. No random tie-breaking.
        closest = candidates[ids, total.argmin(axis=1)]
        trimmed = candidates[ids, (total-loss.max(axis=2)).argmin(axis=1)]
        block = np.argsort(-y, axis=1, kind="stable")[:, :m]
        rows = A[block]
        direction = np.where((rows@closest[:, :, None])[:, :, 0] < 0, -1., 1.)
        top = np.linalg.solve(rows, (direction*y[ids[:, None], block])[:, :, None])
        return np.stack([least, top[:, :, 0], trimmed])


def draws(trials, seed):
    rng = np.random.default_rng(seed)
    x = rng.normal(size=(trials, 4))
    x /= np.linalg.norm(x, axis=1, keepdims=True)
    j = rng.integers(7, size=trials)
    one = np.eye(7)[j]
    b = rng.normal(size=(trials, 7))
    b /= np.sum(np.abs(b), axis=1, keepdims=True)
    return x, one, b


def simulate(A, x, one, background, level, small, batch):
    solver = Fits(A)
    y = np.maximum(0, np.abs(x@A.T)+level*one+small*background)
    errors = np.empty((len(METHODS), len(x)))
    for left in range(0, len(x), batch):
        sl = slice(left, left+batch)
        z = solver.solve(y[sl])
        errors[:, sl] = np.minimum(np.sum((z-x[sl])**2, axis=-1),
                                    np.sum((z+x[sl])**2, axis=-1))
    check(np.all(np.isfinite(errors)), "numerical failure")
    return errors


def records(trials, batch, seed, keys=CASES):
    check(trials > 1 and batch > 0 and seed >= 0, "sample plan")
    x, one, b = draws(trials, seed)
    for key in keys:
        frames = list(designs(key))
        for mode, level, small in SETTINGS:
            baseline_errors = None
            for name, A in zip(LABELS, frames, strict=True):
                errors = simulate(A, x, one, b, level, small, batch)
                if baseline_errors is None:
                    baseline_errors = errors
                for j, method in enumerate(METHODS):
                    val = errors[j]
                    diff = val-baseline_errors[j]
                    yield dict(case=key, candidate=name, model=mode, impulse=level,
                               background=small, trials=trials, seed=seed, decoder=method,
                               mse=f"{val.mean():.10g}", median=f"{np.sqrt(np.median(val)):.10g}",
                               p95=f"{np.sqrt(np.quantile(val, .95)):.10g}",
                               change=f"{diff.mean():.10g}",
                               paired_se=f"{diff.std(ddof=1)/np.sqrt(trials):.10g}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=8192)
    parser.add_argument("--batch", type=int, default=128)
    parser.add_argument("--seed", type=int, default=122912)
    args = parser.parse_args()
    writer = None
    for row in records(args.trials, args.batch, args.seed):
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()
