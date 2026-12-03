"""Finite ALS search for the common dependent Strassen triple."""
import argparse
from itertools import combinations

import numpy as np

from aggregation_audit import U, V, W


def seed():
    factors = [np.zeros((size, 21)) for size in (8, 12, 12)]
    a, b, c = (np.array(x).T for x in (U, V, W))
    for block in range(3):
        terms = slice(block * 7, (block + 1) * 7)
        for index, matrix in enumerate((a, b, c)):
            if index == 0 and block == 2:
                factors[index][:, terms] = np.concatenate((matrix, matrix))
            else:
                factors[index][block * 4:(block + 1) * 4, terms] = matrix
    return factors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--steps', type=int, default=300)
    parser.add_argument('--rank', type=int, choices=(19, 20, 21), default=19)
    parser.add_argument('--noise', type=float, default=0.02)
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--random-starts', type=int, default=0)
    args = parser.parse_args()
    if args.steps < 1 or args.noise < 0 or args.random_starts < 0:
        parser.error('steps must be positive and noise and random starts nonnegative')
    factors = seed()
    target = np.einsum('ir,jr,kr->ijk', *factors)
    expected = np.zeros_like(target)
    for block in range(3):
        for i, j, k in np.ndindex(2, 2, 2):
            for outer in range(2) if block == 2 else (block,):
                expected[4 * outer + 2 * i + j, 4 * block + 2 * j + k,
                         4 * block + 2 * i + k] = 1
    assert np.array_equal(target, expected)
    rng = np.random.default_rng(args.seed)
    best = float('inf')
    layouts = [target.transpose(i, (i + 1) % 3, (i + 2) % 3)
               .reshape(target.shape[i], -1) for i in range(3)]
    starts = list(combinations(range(21), 21 - args.rank))
    if args.random_starts:
        starts = [('random', trial) for trial in range(args.random_starts)]
    for trial, removed in enumerate(starts):
        if args.random_starts:
            current = [rng.standard_normal((size, args.rank)) for size in target.shape]
        else:
            current = [np.delete(factor, removed, axis=1) for factor in factors]
            if trial or args.noise != 0.02:
                current = [factor + args.noise * rng.standard_normal(factor.shape)
                           for factor in current]
        for iteration in range(args.steps):
            for i, flattened in enumerate(layouts):
                other, last = current[(i + 1) % 3], current[(i + 2) % 3]
                products = (other[:, None, :] * last[None, :, :]).reshape(-1, args.rank)
                current[i] = np.linalg.solve(
                    products.T @ products + 1e-10 * np.eye(args.rank),
                    (flattened @ products).T).T
            scales = np.stack([np.linalg.norm(factor, axis=0) for factor in current])
            geometric = np.prod(scales, axis=0)**(1/3)
            current = [factor * (geometric / scale)
                       for factor, scale in zip(current, scales)]
            if iteration % 20 == 0 or iteration == args.steps - 1:
                error = np.linalg.norm(np.einsum('ir,jr,kr->ijk', *current) - target)
                if error < best:
                    best = error
                    print(removed, iteration, float(best), flush=True)
                if error < 1e-6:
                    np.savez('aggregation_candidate.npz', *current)
                    return
    print('Final minimum', best)


if __name__ == '__main__':
    main()
