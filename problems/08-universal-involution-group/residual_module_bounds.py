"""Read the printed GAP coordinates and enumerate invariant degree-nine kernels."""
from ast import literal_eval
from collections import defaultdict
from pathlib import Path
import sys


def reduce_vector(v, basis):
    for row in basis:
        v = min(v, v ^ row)
    return v


def span(rows):
    pivots = []
    for v in rows:
        v = reduce_vector(v, pivots)
        if v:
            pivots = sorted((min(row, row ^ v) for row in pivots), reverse=True)
            pivots.append(v)
            pivots.sort(reverse=True)
    return tuple(pivots)


def image(v, matrix):
    result = 0
    while v:
        bit = v & -v
        result ^= matrix[bit.bit_length() - 1]
        v ^= bit
    return result


def close(basis, matrices, quotient=()):
    while True:
        new = span([*basis, *(reduce_vector(image(v, m), quotient)
                              for m in matrices for v in basis)])
        if len(new) == len(basis):
            return new
        basis = new


def invariant_subspaces(basis, matrices, quotient=()):
    unseen = {image(k, basis) for k in range(1, 1 << len(basis))}
    cyclic = set()
    while unseen:
        orbit = {next(iter(unseen))}
        frontier = list(orbit)
        for x in frontier:
            for m in matrices:
                v = reduce_vector(image(x, m), quotient)
                if v not in orbit:
                    orbit.add(v)
                    frontier.append(v)
        unseen -= orbit
        cyclic.add(span(orbit))
    spaces = {()}
    for c in sorted(cyclic, key=len, reverse=True):
        spaces |= {span(s + c) for s in spaces}
    return spaces


def calculate(lines, list_candidates=False):
    def data(label):
        return literal_eval(next(line[len(label):] for line in lines if line.startswith(label)))
    mats = data("Matrices ")
    top = span(data("Top "))
    bracket = data("Bracket ")
    r5 = span(data("Fifth kernel "))
    dim = len(mats[0])
    units = [1 << i for i in range(dim)]
    reps = span(reduce_vector(v, top) for v in units)
    assert len(top) == 12 and len(reps) == 8
    permutations, partial = mats[:2], mats[2:]
    for m in partial:
        assert all(image(v, m) == v for v in top)
        assert all(not reduce_vector(image(v, m) ^ v, top) for v in units)
    subspaces = invariant_subspaces(reps, permutations, top)
    assert all(not reduce_vector(v, r5) for v in top)
    assert all(not reduce_vector(95, s) for s in subspaces if s)
    assert image(95, partial[1]) ^ 95 == 2048
    assert len(close((2048,), permutations)) == 12
    best = defaultdict(set)
    order5 = defaultdict(set)
    for s in subspaces:
        d = 8 - len(s)
        forced = close(span([*(image(v, m) for v in s for m in bracket),
                             *(image(v, m) ^ v for v in s for m in partial)]), permutations)
        assert all(not reduce_vector(v, top) for v in forced)
        best[d].add(12 - len(forced))
        killed = len(span(r5 + top + s)) - len(r5)
        order5[d].add(248 - killed)
    print("Invariant subspaces:",len(subspaces))
    for d in sorted(best):
        print("ninth rank", 24+d, "tenth rank at most", max(best[d]),
              "fifth-step exponents", sorted(order5[d]))
    assert len(subspaces) == 8
    assert sorted(best) == [0, 2, 3, 4, 5, 6, 8]
    assert all(max(best[d]) == 0 for d in best if d < 8)
    top_spaces = invariant_subspaces(top, permutations)
    candidates = top_spaces | {span(top + s) for s in subspaces if s}
    assert len(top_spaces) == 47 and len(candidates) == 54
    print("Candidate kernels:", len(candidates))
    if list_candidates:
        for basis in sorted(candidates, key=lambda c: (len(c), c)):
            print("log order", 268 - len(basis), "kernel basis", list(basis))
    return best, order5


if __name__ == "__main__":
    calculate(Path(sys.argv[1]).read_text().splitlines(), "--candidates" in sys.argv[2:])
