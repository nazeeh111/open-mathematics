"""Search for a saving in the 16 terms on the jointly dependent six-sets."""
import json
from fractions import Fraction
from pathlib import Path

import numpy as np

SLOTS = (4, 9, 12, 15, 17, 19, 22, 25, 28, 32, 34, 35, 38, 40, 44, 48)


def factors():
    rows = json.loads(Path(__file__).with_name('baseline48.json').read_text())
    t = np.array([[[float(Fraction(x)) for x in v] for v in rows[j-1]] for j in SLOTS])
    result = []
    for a in t.transpose(1, 2, 0):
        q, s, _ = np.linalg.svd(a, full_matrices=False)
        assert np.sum(s > 1e-9) == 8
        result.append(q[:, :8].T @ a)
    return result


def tensor(f):
    return np.einsum('ir,jr,kr->ijk', *f, optimize=True)


def search():
    orig = factors()
    target = tensor(orig)
    unfolds = [target.transpose(i, (i+1)%3, (i+2)%3).reshape(8, 64) for i in range(3)]
    rng = np.random.default_rng(26)
    for start in range(32):
        if start < 16:
            f = [np.delete(x, start, axis=1) + 0.02*rng.normal(size=(8, 15)) for x in orig]
        else:
            f = [rng.normal(size=(8, 15)) for _ in orig]
        for step in range(600):
            for i in range(3):
                v, w = f[(i+1)%3], f[(i+2)%3]
                kr = (v[:, None, :] * w[None, :, :]).reshape(64, 15)
                f[i] = np.linalg.lstsq(kr, unfolds[i].T, rcond=1e-12)[0].T
            norm = np.maximum(np.linalg.norm(f, axis=1), 1e-15)
            geom = np.prod(norm, axis=0)**(1/3)
            f = [x * (geom/n) for x, n in zip(f, norm)]
        residual = np.linalg.norm(tensor(f)-target)
        print(start+1, f'{residual:.9g}', flush=True)
        if residual < 1e-6:
            np.savez(f'core-{start+1}.npz', factors=f)


if __name__ == '__main__':
    search()
