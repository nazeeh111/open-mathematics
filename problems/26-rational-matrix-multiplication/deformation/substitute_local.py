"""Exact coloop substitutions and modular Koszul bounds on local residuals."""
import argparse
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import random

from triple_slice import rref
from flips import load, normalize
from local_rank import mod3, pack, rank


def quotient(vector, direction):
    i = next(i for i, x in enumerate(direction) if x)
    return tuple(vector[j] * direction[i] - vector[i] * direction[j]
                 for j in range(len(direction)) if i != j)


def substitutions(terms):
    for axis in range(3):
        vectors = [(i, vector[axis]) for i, vector, _ in terms]
        dimension = len(rref(v for _, v in vectors))
        for i, vector in vectors:
            if len(rref(v for j, v in vectors if i != j)) == dimension:
                continue
            for side in ((axis+1)%3, (axis+2)%3):
                direction = next(f[side] for j, f, _ in terms if j == i)
                residual = []
                for j, f, s in terms:
                    if i == j:
                        continue
                    t, v = normalize(quotient(f[side], direction))
                    if t:
                        residual.append((j, f[:side] + (v,) + f[side+1:], s*t))
                yield (i, axis, side), tuple(residual)


@lru_cache(maxsize=None)
def wedge_positions(n, p):
    targets = {x: i for i, x in enumerate(combinations(range(n), p+1))}
    return [(targets[tuple(sorted((*x, i)))], j, i,
             (-1)**sum(t < i for t in x))
            for j, x in enumerate(combinations(range(n), p))
            for i in range(n) if i not in x]


def koszul(factors, scales, axis, projection, p):
    u, v, w = factors[axis:] + factors[:axis]
    n = len(projection)
    vw = len(v[0])
    ww = len(w[0])
    projected = [[sum(x*y for x,y in zip(row, a)) % 3 for row in projection] for a in u]
    matrix = [[0] * (comb(n,p) * vw) for _ in range(comb(n,p+1) * ww)]
    for a,b,c,s in zip(projected, v, w, scales):
        outer = [(i, j, s*x*y) for i, x in enumerate(c) if x
                 for j, y in enumerate(b) if y]
        for i,j,k,sign in wedge_positions(n,p):
            scalar = sign*a[k]
            if scalar:
                for row,col,value in outer:
                    matrix[i*ww+row][j*vw+col] += scalar*value
    return rank(map(pack, matrix))


def bounds(terms, trials, target):
    factors = [[v[a] for _,v,_ in terms] for a in range(3)]
    coords = [list(rref(vecs)) for vecs in factors]
    factors = [[tuple(v[i] for i in cc) for v in vs] for vs,cc in zip(factors, coords)]
    scales = [s for _,_,s in terms]
    q = [len(c) for c in coords]
    best = max(q)
    witness = ('flattening', q)
    rng = random.Random(1203)
    for n,p in ((3,1),(5,2),(7,3)):
        denominator = comb(n-1,p)
        for axis in range(3):
            if q[axis] < n:
                continue
            for trial in range(trials):
                projection = ([[int(i == j) for j in range(q[axis])] for i in range(n)]
                              if trial == 0 else
                              [[rng.randrange(3) for _ in range(q[axis])] for _ in range(n)])
                value = koszul(factors, list(map(mod3, scales)), axis, projection, p)
                lower = (value + denominator-1)//denominator
                if lower > best:
                    best = lower
                    witness = ('koszul', n, p, axis, trial, value, denominator, projection)
                if best >= target:
                    return best, witness
    return best, witness


def search(terms, trials, depth, target):
    if not terms:
        return 0, []
    if len(terms) < target:
        return 0, []
    best, witness = bounds(terms, trials, target)
    best_path = [witness]
    if depth == 0 or best >= target:
        return best, best_path
    for choice, residual in substitutions(terms):
        lower, path = search(residual, trials, depth-1, target-1)
        if lower+1 > best:
            best = lower+1
            best_path = [('substitution', choice), *path]
            if best >= target:
                break
    return best, best_path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed', type=Path)
    parser.add_argument('subsets', type=Path)
    parser.add_argument('--trials', type=int, default=5)
    parser.add_argument('--depth', type=int, default=1)
    args = parser.parse_args()
    seed = load(args.seed)
    for line in args.subsets.read_text().splitlines():
        indices = list(map(int, line.split('#', 1)[0].split()))
        terms = tuple((i,*seed[i]) for i in indices)
        print("Residual", indices, flush=True)
        candidates = list(substitutions(terms))
        print("Substitutions", [choice for choice, _ in candidates], flush=True)
        for choice, residual in candidates:
            lower, proof = search(residual, args.trials, args.depth-1, len(indices)-1)
            print(choice, len(residual), "projected lower bound", lower, proof, flush=True)
            if lower >= len(indices)-1:
                print("Certified", len(indices), flush=True)
                break


if __name__ == '__main__':
    main()
