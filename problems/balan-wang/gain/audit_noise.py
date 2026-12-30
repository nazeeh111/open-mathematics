"""Independent numerical replay of noise.csv. Does not import the simulator.

Calculate the positive column normalization by symmetric eigendecomposition.
For least squares maximize the length of the signed-data projection.
For interpolation compute only the residuals on the three omitted rows.
Compare the five summary statistics, allowing for floating point error.
"""
from argparse import ArgumentParser
import csv
from itertools import combinations
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
FIELDS = ["case", "candidate", "model", "impulse", "background", "trials",
          "seed", "decoder", "mse", "median", "p95", "change", "paired_se"]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def read(p):
    return json.loads(p.read_bytes())


def polar(a, d):
    X = a*d[:, None]
    values, vectors = np.linalg.eigh(X.T@X)
    Q = X@((vectors/np.sqrt(values))@vectors.T)
    require(abs(Q.T@Q-np.eye(4)).max() < 1e-10, "rank")
    return Q/np.sqrt((Q**2).sum(axis=1).max())


def arrays(stem):
    key = stem+'.json'
    raw = read(HERE.parent/'orbits/unit'/key)["rows"]
    a = np.array(raw, float)
    a /= abs(a).max()
    yield polar(a, 1/np.sqrt((a*a).sum(axis=1)))
    for p in [HERE.parent/'orbits/scale', HERE/'weights']:
        obj = read(p/key)
        require(raw == obj["rows"], "directions")
        w = np.asarray(obj["weights"], float)
        yield polar(a, np.sqrt(w/w.sum()))


def patterns(m):
    # Opposite orientation to the simulator. Global sign has no effect.
    b = np.arange(2**(m-1))[:, None]
    return np.where((b >> np.arange(m-1, -1, -1)) & 1, 1., -1.)


def distances(X, z):
    a = np.sum((X-z)**2, axis=1)
    b = np.sum((X+z)**2, axis=1)
    return np.minimum(a, b)


def evaluate(X, Y, A):
    # Q^T Q is a scalar multiple of the identity.
    q = np.sum(A**2)/4
    signs = patterns(7)
    x = np.empty_like(X)
    for i in range(0, len(X), 257):
        s = slice(i, i+257)
        cand = (Y[s, None, :]*signs)@A/q
        j = (cand**2).sum(axis=2).argmax(axis=1)
        x[s] = cand[np.arange(len(j)), j, :]
    yield distances(X, x)
    best = np.full(len(X), np.inf)
    reduced = best.copy()
    start = np.empty_like(X)
    trim = np.empty_like(X)
    sg = patterns(4)
    ids = np.arange(len(X))
    for block in combinations(range(7), 4):
        inside = list(block)
        rest = [i for i in range(7) if i not in block]
        h = np.linalg.solve(A[inside], np.eye(4))
        z = (Y[:, None, inside]*sg) @ h.T
        r = abs(abs(z@A[rest].T)-Y[:, None, rest])
        r.sort(axis=2)
        for cnt, loss, result in [(3, best, start), (2, reduced, trim)]:
            partial = r[:, :, :cnt].sum(axis=2)
            winner = partial.argmin(axis=1)
            val = partial[ids, winner]
            selected = val < loss
            loss[selected] = val[selected]
            result[selected] = z[ids[selected], winner[selected]]
    # Re-solve on the four largest entries, using stable ordering at zero.
    signed = np.where(start@A.T >= 0, Y, -Y)
    order = np.argsort(-Y, axis=1, kind="stable")[:, :4]
    square = A[order]
    top = (np.linalg.inv(square)@signed[ids[:, None], order][:, :, None])[:, :, 0]
    yield distances(X, top)
    yield distances(X, trim)


def main(path):
    with path.open(newline="") as f:
        reader = csv.DictReader(f)
        rows = list(reader)
        require(reader.fieldnames == FIELDS and len(rows) == 108 and
                all(set(row) == set(FIELDS) for row in rows), "CSV layout")
    n = 8192
    generator = np.random.Generator(np.random.PCG64(122912))
    X = generator.standard_normal((n, 4))
    X = X/np.sqrt((X**2).sum(axis=1))[:, None]
    ids = generator.integers(low=0, high=7, size=n)
    noise = generator.standard_normal((n, 7))
    noise /= abs(noise).sum(axis=1)[:, None]
    seen = 0
    largest = 0
    for case in ['random-4', 'free-4', 'fourier-4']:
        designs = list(arrays(case))
        for mode, pos, level in [('single', .0001, 0.), ('single', .05, 0.),
                                 ('background', 0., .002), ('mixed', .25, .002)]:
            initial = {}
            for name, A in zip(['unit first', 'Euclidean weights', 'sum weights'],
                               designs, strict=True):
                y = abs(X@A.T)
                y[np.arange(n), ids] += pos
                y = (y+level*noise).clip(min=0)
                for method, val in zip(['least squares', 'sum two steps', 'trim one'],
                                       evaluate(X, y, A), strict=True):
                    row = rows[seen]
                    require(list(row.values())[:8] == [case, name, mode, str(pos), str(level),
                            str(n), "122912", method], "record labels")
                    change = val-initial.setdefault(method, val)
                    computed = [np.average(val), np.sqrt(np.quantile(val, .5)),
                                np.sqrt(np.percentile(val, 95)), np.average(change),
                                np.sqrt(((change-change.mean())**2).sum()/(n*(n-1)))]
                    for key, predicted in zip(FIELDS[8:], computed, strict=True):
                        got = float(row[key])
                        err = abs(predicted-got)
                        require(err <= 3e-11+6e-10*abs(predicted),
                                (case, name, mode, pos, method, key, predicted, got))
                        largest = max(largest, err)
                    seen += 1
        print(case, "checked", seen, "records so far", flush=True)
    print("Verified", seen, "records. Largest absolute discrepancy", largest)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, nargs="?", default=HERE/"noise.csv")
    main(parser.parse_args().path)
