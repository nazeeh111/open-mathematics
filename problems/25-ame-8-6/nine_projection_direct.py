"""Replay certified constraints by direct contraction, without character factorization."""
import re
from itertools import combinations
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SITES = tuple(range(9))
ROOTS = np.array([1, 3, 2, 6, 4, 5], dtype=np.int32)


def matrices():
    source = (HERE / 'nine_projection.cpp').read_text()
    result = []
    for name in 'GBHC':
        block = source.split(f'const int {name}[9][9] = {{')[1].split('};')[0]
        result.append(np.array(list(map(int, re.findall(r'\d+', block)))).reshape(9, 9))
    return result


def amplitudes(labels, g, b, h, c):
    # Full nine-site polynomial, including the exterior-exterior terms.
    x, y = labels // 3, labels % 3
    binary = sum(g[i, j] * x[i] * x[j] for i, j in combinations(SITES, 2))
    ternary = sum(h[i, j] * x[i] * x[j] + c[i, j] * y[i] * y[j]
                  for i, j in combinations(SITES, 2))
    ternary += sum(b[i, j] * x[i] * y[j] for i in SITES for j in SITES)
    return (3 * binary + 2 * ternary) % 6


def row(site, internal, u, v, data):
    exterior = sorted(set(SITES) - set(internal) - {site})
    labels = np.empty((9, 6, 1296), dtype=np.int32)
    labels[site] = np.arange(6)[:, None]
    for i, which in enumerate(exterior):
        labels[which] = (np.arange(1296) // 6**i) % 6
    labels[internal] = np.array(u)[:, None, None]
    ket = ROOTS[amplitudes(labels, *data)]
    labels[internal] = np.array(v)[:, None, None]
    bra = ROOTS[-amplitudes(labels, *data) % 6]
    contracted = (ket @ bra.T) % 7
    assert contracted.trace() % 7 == 0
    return contracted.ravel()


def main():
    pivots = [{} for _ in SITES]
    data = matrices()
    for line in (HERE / 'nine_projection_rows.txt').read_text().splitlines():
        site, *rest = map(int, line.split())
        internal, u, v = rest[:4], rest[4:8], rest[8:]
        assert len(set([site] + internal)) == 5 and u != v
        r = row(site, internal, u, v, data)
        basis = pivots[site]
        for i in sorted(basis):
            r = (r - r[i] * basis[i]) % 7
        nz = np.flatnonzero(r)
        assert len(nz)
        i = int(nz[0])
        basis[i] = r * pow(int(r[i]), -1, 7) % 7
    counts = [len(b) for b in pivots]
    assert counts == [35] * 9
    print('Direct contraction ranks:', counts)


if __name__ == '__main__':
    main()
