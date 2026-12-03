"""Discover a center-aggregated star certificate; the replay needs no solver."""

import argparse
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from six_count import key, known, polynomial_row, verify
from split_purity import inventories


def labels(n):
    center = [(1, 0, 0, 0), (0, 0, 0, 1)]
    for types in product(center, inventories(n), inventories(7 - n)):
        for mode in ("s", "p", "x"):
            if mode == "s" and (types[0][3] + sum(t[1] + t[2] for t in types[1:])) % 2:
                continue
            yield mode, types
    for a, b in [("s", "p"), ("p", "s")]:
        for c, e, i, j in product(center, inventories(1), range(n), range(8 - n)):
            yield "h", a, b, (c, e, (n - 1 - i, 0, i, 0), (7 - n - j, 0, j, 0))
        for t, u in product(inventories(n - 1), inventories(7 - n)):
            yield "local", a, b, ((1, 0, 0, 0), (1, 0, 0, 0), t, u)


def search(n, seconds):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix, vstack

    columns = {
        key(t)
        for t in product(
            [(1, 0, 0, 0), (0, 0, 0, 1)], inventories(n), inventories(7 - n)
        )
    }
    fixed = {t: known(n, t) for t in columns}
    free = sorted(t for t, v in fixed.items() if v is None)
    indices = {t: i for i, t in enumerate(free)}
    ii, jj, entries, constants, scales, tags = [], [], [], [], [], []
    for tag in labels(n):
        r = polynomial_row(n, tag, joint_center=True)
        c = sum(z * fixed[t] for t, z in r.items() if z and t not in indices)
        coeff = [(indices[t], z) for t, z in r.items() if z and t in indices]
        if not coeff:
            if c < 0:
                return [(tag, 1)]
            continue
        scale = max(abs(z) for _, z in coeff)
        for j, z in coeff:
            ii.append(len(tags))
            jj.append(j)
            entries.append(-z / scale)
        tags.append(tag)
        scales.append(scale)
        constants.append(float(c / scale))
    A = coo_matrix((entries, (ii, jj)), shape=(len(tags), len(free))).tocsr()
    equations = vstack([A.T, coo_matrix(np.array(constants)[None, :])])
    result = linprog(
        np.ones(len(tags)),
        A_eq=equations,
        b_eq=[0] * len(free) + [-1],
        bounds=(0, None),
        options={"time_limit": seconds},
    )
    if not result.success:
        print(result.message)
        return None
    weights = []
    for tag, scale, x in zip(tags, scales, result.x):
        w = round(Fraction(float(x)) * 2**52 / scale)
        if w > 0:
            weights.append((tag, w))
    return weights


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("neighbors", type=int, choices=range(1, 8))
    parser.add_argument("output", type=Path, help="new certificate JSON path")
    parser.add_argument(
        "--seconds", type=float, default=240, help="dual solver time limit"
    )
    args = parser.parse_args()
    if args.output.exists():
        parser.error("output already exists")
    candidate = search(args.neighbors, args.seconds)
    if candidate:
        verify(args.neighbors, candidate, joint_center=True)
        with args.output.open("x") as output:
            json.dump(candidate, output, separators=(",", ":"))
            output.write("\n")
