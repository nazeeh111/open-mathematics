"""Alternating least-squares search from each single deletion. Requires NumPy."""
import itertools
import json
from fractions import Fraction
from pathlib import Path

import numpy as np


def target_tensor():
    target = np.zeros((16, 16, 16))
    for i, j, k in itertools.product(range(4), repeat=3):
        target[4*i+j, 4*j+k, 4*i+k] = 1
    return target


def search(seed_path=None):
    target = target_tensor()
    unfolds = [target.transpose(i, (i+1) % 3, (i+2) % 3).reshape(16, 256)
               for i in range(3)]
    terms = json.loads((seed_path or Path(__file__).with_name('baseline48.json')).read_text())
    if len(terms) != 48:
        raise ValueError('Expected a 48-term seed.')
    original = np.array([[[float(Fraction(x)) for x in v] for v in t] for t in terms])
    for drop in range(len(original)):
        factors = list(np.delete(original, drop, axis=0).transpose(1, 2, 0).copy())
        for sweep in range(300):
            for i in range(3):
                v, w = factors[(i+1) % 3], factors[(i+2) % 3]
                products = (v[:, None, :] * w[None, :, :]).reshape(256, 47)
                gram = products.T @ products
                # Relative diagonal damping regularizes poorly conditioned steps.
                scale = np.maximum(np.diag(gram), 1e-14)
                gram.flat[::48] += scale * 1e-8
                factors[i] = np.linalg.solve(gram, (unfolds[i] @ products).T).T
            norms = np.maximum(np.linalg.norm(factors, axis=1), 1e-14)
            geom = np.prod(norms, axis=0)**(1/3)
            factors = [v*(geom/n) for v, n in zip(factors, norms)]
        approx = np.einsum('ir,jr,kr->ijk', *factors, optimize=True)
        error = np.linalg.norm(approx-target)
        print(f'{drop+1:2d} {error:.9g}', flush=True)
        if error < 1e-5:
            np.savez(f'candidate-{drop+1}.npz', factors=factors)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path, nargs='?')
    search(parser.parse_args().seed)
