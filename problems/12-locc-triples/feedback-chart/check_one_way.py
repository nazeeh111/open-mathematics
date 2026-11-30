"""Replay exact rational no-hollow certificates for both one-way directions.

The optional certificate generator is investigation code; this checker needs
only Python's standard library. No floating-point calculations enter a check.
"""
from fractions import Fraction as Q
from pathlib import Path
import gzip
import json
import time
import instance as ex

SCALE = 10**8
MARGIN = Q(1, 1000)
GLOBAL_MARGIN = Q(1, 10**8)


def transpose(a):
    return tuple(zip(*a))


def observables(enc, reverse=False):
    if reverse:
        enc = tuple(transpose(a) for a in enc)
    _, w, v = enc
    relative = ex.matrix_product(ex.adjoint(w), v)
    out = []
    for a in (v, relative):
        star = ex.adjoint(a)
        out.append(tuple(tuple(ex.scale(Q(1, 2), ex.add(a[i][j], star[i][j]))
                               for j in range(4)) for i in range(4)))
        out.append(tuple(tuple(ex.mul((Q(0), -Q(1, 2)),
                                      ex.add(a[i][j], ex.scale(-1, star[i][j])))
                               for j in range(4)) for i in range(4)))
    return tuple(out)


def phase(t, sign):
    return sign * (1-t*t)/(1+t*t), sign * 2*t/(1+t*t)


def linear_system(hs, patch, depth, i, j):
    denominator = 2**depth
    za = phase(-1 + Q(2*i+1, denominator), -1 if patch & 1 else 1)
    zb = phase(-1 + Q(2*j+1, denominator), -1 if patch & 2 else 1)
    ca = ex.conjugate(za)
    out = []
    for h in hs:
        d0 = (h[0][0][0]+h[1][1][0]+2*ex.mul(h[0][1], za)[0])/2
        d1 = (h[2][2][0]+h[3][3][0]+2*ex.mul(h[2][3], zb)[0])/2
        off = ex.scale(Q(1, 2), ex.add(ex.add(h[0][2], ex.mul(h[0][3], zb)),
                     ex.add(ex.mul(h[1][2], ca), ex.mul(h[1][3], ex.mul(ca, zb)))))
        out.append(((d0+d1)/2, off[0], -off[1], (d0-d1)/2))
    return out


def trust_bound(lin, lam):
    """Exact sphere lower bound; positive definiteness certified by Sylvester."""
    a = [row[0] for row in lin]
    m = [row[1:] for row in lin]
    b = [sum(m[k][i]*a[k] for k in range(4)) for i in range(3)]
    q = [[sum(m[k][i]*m[k][j] for k in range(4)) - (lam if i == j else 0)
          for j in range(3)] for i in range(3)]
    aa, bb, cc = q[0]
    _, dd, ee = q[1]
    _, _, ff = q[2]
    adj = ((dd*ff-ee*ee, cc*ee-bb*ff, bb*ee-cc*dd),
           (cc*ee-bb*ff, aa*ff-cc*cc, bb*cc-aa*ee),
           (bb*ee-cc*dd, bb*cc-aa*ee, aa*dd-bb*bb))
    det = aa*adj[0][0]+bb*adj[0][1]+cc*adj[0][2]
    assert aa > 0 and aa*dd-bb*bb > 0 and det > 0, 'invalid curvature certificate'
    penalty = sum(b[i]*adj[i][j]*b[j] for i in range(3) for j in range(3))/det
    return sum(value*value for value in a)+lam-penalty


def check_cover(rows):
    leaves = {(patch, depth, i, j) for patch, depth, i, j, _ in rows}
    assert len(leaves) == len(rows), 'duplicate leaf'
    maximum = max(row[1] for row in rows)
    assert maximum <= 20, 'unexpected cover depth'
    visited = set()
    def walk(patch, depth, i, j):
        key = patch, depth, i, j
        if key in leaves:
            visited.add(key)
            return
        assert depth < maximum, 'uncovered parameter box'
        for a in (0, 1):
            for b in (0, 1):
                walk(patch, depth+1, 2*i+a, 2*j+b)
    for patch in range(4):
        walk(patch, 0, 0, 0)
    assert visited == leaves, 'overlapping or out-of-domain leaves'


def main():
    start = time.monotonic()
    enc, error = ex.encodings()
    # Midpoint matrices differ entrywise in both real coordinates by error.
    # For error <= 10^-15, every Hermitian-part operator norm is < 5/4;
    # changing both phase parameters by radius r changes F by <= sqrt(2)r.
    # Thus the four-expectation norm changes by <8r. Encoding perturbation
    # contributes <100*error, including the relative matrix product.
    assert error <= Q(1, 10**15)
    assert abs(enc[1][2][2][1])-error > Q(1, 2)
    # If the full relative-expectation norm is delta, the W equation bounds
    # the two within-pair probability imbalances by 3*delta and 2*delta.
    # Equalizing each pair gives a W-hollow unit vector y with
    # ||x-y||^2 <= 5*delta. The remaining four expectations change in
    # Euclidean norm by <=4||x-y||, so MARGIN <=delta+sqrt(80*delta).
    assert MARGIN > GLOBAL_MARGIN
    assert (MARGIN-GLOBAL_MARGIN)**2 > 80*GLOBAL_MARGIN
    path = Path(__file__).with_name('one_way_cover.json.gz')
    with gzip.open(path, 'rt') as stream:
        data = json.load(stream)
    assert data['version'] == 1
    for reverse, name in ((False, 'forward'), (True, 'reverse')):
        rows = data[name]
        check_cover(rows)
        hs = observables(enc, reverse)
        for number, (patch, depth, i, j, numerator) in enumerate(rows):
            lin = linear_system(hs, patch, depth, i, j)
            value = trust_bound(lin, Q(numerator, SCALE))
            required = 8*Q(1, 2**depth)+MARGIN+100*error
            assert value > required*required, (name, number, 'insufficient lower bound')
        print(f'{name}: {len(rows)} exact rational leaves; flat-ray residual > {MARGIN}', flush=True)
    print(f'Both directions: full relative-expectation norm > {GLOBAL_MARGIN} on every unit vector.')
    print(f'Both one-way directions excluded; checked in {time.monotonic()-start:.1f}s.')


if __name__ == '__main__':
    main()
