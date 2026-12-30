"""Independent face separation, volume and order checks on the small examples."""
from itertools import combinations
from pathlib import Path
import ast
from coordinates import SITES, STEPS, example
from mesh import run
from paths import paths, lift

def det(x, y, z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            + x[1]*(y[2]*z[0]-y[0]*z[2])
            + x[2]*(y[0]*z[1]-y[1]*z[0]))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))


def separate(P, X, Y):
    """Sum supporting functionals to force strict separation off shared vertices."""
    A, B = set(X), set(Y)
    I = A & B
    left, right = A-I, B-I

    def planes():
        for cell in X, Y:
            for i, j, k in combinations(cell, 3):
                yield sub(P[i], P[j]), sub(P[k], P[j])
        for i, j in combinations(X, 2):
            for u, v in combinations(Y, 2):
                yield sub(P[i], P[j]), sub(P[u], P[v])

    for u, v in planes():
        w = {i: det(u, v, P[i]) for i in A | B}
        for sign in (-1, 1):
            lo = max(sign*w[i] for i in A)
            hi = min(sign*w[i] for i in B)
            if lo < hi:
                assert not I
                return
            if lo == hi and I:
                left = {i for i in left if sign*w[i] == lo}
                right = {i for i in right if sign*w[i] == hi}
                if not left and not right:
                    return
    raise AssertionError((X, Y))


def audit(P, cells, closed):
    assert len({frozenset(cell) for cell in cells}) == len(cells)
    assert all(len(set(x) & set(y)) == 3
               for x, y in zip(cells, cells[1:]+cells[:int(closed)]))
    count = 0
    for a, b in combinations(cells, 2):
        separate(P, a, b)
        count += 1
    faces = {}
    total = 0
    for c in cells:
        a, b, d, e = (P[i] for i in c)
        vol = abs(det(sub(b, a), sub(d, a), sub(e, a)))
        assert vol > 0
        total += vol
        for f in combinations(c, 3):
            faces[f] = faces.get(f, 0)+1
    assert max(faces.values()) <= 2
    surface = 0
    for f, n in faces.items():
        if n == 1:
            a, b, d = (P[i] for i in f)
            z = det(a, b, d)
            assert z
            for v in P:
                assert (1 if z > 0 else -1)*det(sub(b, a), sub(d, a), sub(v, a)) <= 0
            surface += abs(z)
    assert surface == total
    print('Common-face and volume audit:', count, 'cell pairs')


def kernel_inputs():
    text = Path(__file__).with_name('BranchingEdges.lean').read_text()
    section = text.split('def records : List (Nat × List Cell) :=')[1]
    records = ast.literal_eval(section.split('set_option')[0].strip())
    labels = {k: i for i, k in enumerate(SITES)}
    target = [(labels[a], list(map(list, lift(labels, row))))
              for a, row in zip(STEPS, paths()[1:])]
    assert records == target
    print('Lean and mesh programs agree on all 13 steps.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    kernel_inputs()
    for flat in (False, True):
        sites, route = run(1, flat)
        assert sites == example(1, flat)[0]
        audit(sites, route, not flat)
