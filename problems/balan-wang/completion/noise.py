"""Paired noisy amplitude reconstructions. Results here are simulations."""
import argparse
import csv
from hashlib import sha256
from itertools import product
from pathlib import Path

import numpy as np

from optimal import prove
from verify import read, require, verify

BASE = Path(__file__).resolve().parent
NAMES = ['original', 'including', 'joint', 'harmonic', 'optimized']
NOISE = (.0005, .002, .005, .01, .02, .05, .1, .2)
SEED = 2026122903
SIZE = 4096
SIGNS = np.array([(1, *q) for q in product((1, -1), repeat=6)], dtype=float)


def arrays():
    def data(key):
        c = read(BASE/'certificates'/f'{key}4.json.gz')
        verify(c)
        return c
    def frame(c, v):
        a = np.array(c['fixed']+[v], dtype=float)
        return a/np.linalg.norm(a, axis=1, keepdims=True)
    c = data('random')
    result = [frame(c, c['initial']), frame(c, c['added']), frame(c, prove(c)['use'])]
    for key in ('deleted', 'optimized'):
        c = data(key)
        result.append(frame(c, c['initial']))
    return np.stack(result)


def draw(i):
    rng = np.random.default_rng([SEED, i])
    x = rng.normal(size=(SIZE, 4))
    return x/np.linalg.norm(x, axis=1, keepdims=True), rng.normal(size=(SIZE, 7))


def loss(x, y):
    return np.minimum(np.sum((x-y)**2, axis=1), np.sum((x+y)**2, axis=1))


def fit(signal, y, null, inverse):
    # For nonnegative y the smallest residual over sign choices gives
    # a global amplitude least-squares solution. Retain the first tie.
    best = np.full(len(y), np.inf)
    data = np.empty_like(y)
    for pattern in SIGNS:
        z = y*pattern
        r = np.sum((z@null)**2, axis=1)
        use = r < best
        best[use] = r[use]
        data[use] = z[use]
    return loss(signal, data@inverse.T)


def direct(x, a, y):
    # Separate scalar check. Use all signings, both global signs and
    # evaluate the actual amplitude residual after solving each fit.
    signs = np.array(list(product([-1., 1.], repeat=7)))
    z = np.linalg.lstsq(a, (y*signs).T, rcond=None)[0].T
    r = np.sum((np.abs(z@a.T)-y)**2, axis=1)
    return loss(x[None, :], z[[np.argmin(r)]])[0]


def block(frames, i):
    x, g = draw(i)
    result = np.empty((len(NOISE), len(frames), SIZE))
    for j, a in enumerate(frames):
        null = np.linalg.qr(a, mode='complete')[0][:, 4:]
        inverse = np.linalg.pinv(a)
        clean = np.abs(x@a.T)
        for k, s in enumerate(NOISE):
            y = np.maximum(0., clean + (s/2)*g)
            err = fit(x, y, null, inverse)
            for b in (i % SIZE, 137, SIZE-1):
                require(abs(err[b]-direct(x[b], a, y[b])) < 2e-11, 'spot check failed')
            result[k, j] = err/(s*s)
    return result


def experiment(count, cache=None):
    frames = arrays()
    digest = sha256(Path(__file__).read_bytes()+frames.tobytes()).hexdigest()
    chunks = []
    if cache:
        cache.mkdir(parents=True, exist_ok=True)
    for i in range(count):
        p = cache/f'{digest}-{i}.npy' if cache else None
        if p and p.exists():
            data = np.load(p, allow_pickle=False)
        else:
            data = block(frames, i)
            if p:
                tmp = p.with_suffix('.part.npy')
                np.save(tmp, data, allow_pickle=False)
                tmp.replace(p)
        require(data.shape == (len(NOISE), len(frames), SIZE) and
                np.isfinite(data).all() and np.all(data >= 0), 'bad simulation data')
        chunks.append(data)
        print(f'{i+1}/{count} paired blocks', flush=True)
    return np.concatenate(chunks, axis=-1)


def records(losses):
    n = losses.shape[-1]
    for k, s in enumerate(NOISE):
        for j, label in enumerate(NAMES):
            v = losses[k, j]
            w = v-losses[k, 0]
            yield [label, str(s), n, f'{v.mean():.9f}', f'{v.std(ddof=1)/np.sqrt(n):.9f}',
                   f'{w.mean():.9f}', f'{w.std(ddof=1)/np.sqrt(n):.9f}',
                   int(np.count_nonzero(v*s**2 > .2**2))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path, help='new summary CSV')
    parser.add_argument('--cache', type=Path, help='directory for resumable blocks')
    parser.add_argument('--blocks', type=int, default=16)
    args = parser.parse_args()
    require(args.blocks > 0 and not args.output.exists(), 'positive block count and new output required')
    losses = experiment(args.blocks, args.cache)
    with args.output.open('x', newline='', encoding='utf-8') as f:
        writer = csv.writer(f, lineterminator='\n')
        writer.writerow(['design', 'sigma', 'n', 'mse_over_sigma2', 'se', 'change_from_original',
                         'paired_se', 'distance_above_0.2'])
        writer.writerows(records(losses))


if __name__ == '__main__':
    main()
