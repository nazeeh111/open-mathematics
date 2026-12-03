"""Finite split-channel search with exact rational witness checks."""
from fractions import Fraction as Q
from itertools import combinations, product
import json
from pathlib import Path
import random

import numpy as np

from project import basis, dot, eye, load, matrices, perp

P = 101


def channels(u, v):
    # L is any basis of a complement to <u> in v-perp.
    base = basis([u])
    left = []
    for w in perp(basis([v]), 6):
        joined = basis((*base, w))
        if len(joined) > len(base):
            left.append(w)
            base = joined
    assert len(left) == 4
    # Choose four rows in u-perp and dualize against L.
    right = []
    for w in perp(basis([u]), 6):
        test = [tuple(dot(x, z) for x in left) for z in (*right, w)]
        if len(basis(test)) > len(right):
            right.append(w)
    change = basis([[dot(x, z) for z in right] + list(e) for x, e in zip(left, eye(4))])
    assert [x[:4] for x in change] == list(eye(4))
    right = [[dot(a, b) for b in zip(*right)] for a in zip(*(x[4:] for x in change))]
    assert [tuple(dot(x, z) for z in right) for x in left] == list(eye(4))
    assert not any(dot(x, v) for x in left) and not any(dot(u, z) for z in right)
    return left, right


def features(factors, slack, base):
    return [[dot(row, slack) for row in form] +
            [dot(row, x) for row in form for x in base] for form in factors]


def integer_mod(x):
    return x.numerator * pow(x.denominator, -1, P) % P if isinstance(x, Q) else x % P


def reduce_mod(row, rb):
    x = row.copy()
    for v, pivot in rb:
        x = (x - x[pivot] * v) % P
    return x


def choices(full, rng, starts):
    forms = np.array([[integer_mod(x) for x in row] for row in full], dtype=np.int64)
    # Selected row constraints directly specify linear equations for graph map.
    pivots = np.zeros((4, 20), dtype=np.int64)
    masks = {}
    known = set()
    for trial in range(starts):
        rb, chosen = [], []
        if trial == 0:
            order = []
        else:
            order = list(range(len(forms)))
            rng.shuffle(order)
        for idx in reversed(order):
            row = reduce_mod(forms[idx], rb)
            j = next((i for i in range(4) if row[i]), None)
            if j is not None:
                rb.append((row * pow(int(row[j]), -1, P) % P, j))
                chosen.append(idx)
                if len(rb) == (4 if trial % 5 else 3):
                    break
        ids = tuple(sorted(chosen))
        if ids in known:
            continue
        known.add(ids)
        pivots.fill(0)
        for r, j in reversed(rb):
            pivots[j] = (r - r[:4] @ pivots) % P
        zero = np.nonzero(~np.any((forms[:, 4:] - forms[:, :4] @ pivots[:, 4:]) % P, axis=1))[0]
        mask = sum(1 << int(idx) for idx in zero)
        masks.setdefault(mask, ids)
    for trial in range(max(4,starts//6)):
        residual = forms.copy()
        ids = []
        weight = np.array([1 + rng.randrange(4) for _ in forms])
        if not trial:
            weight.fill(1)
        for _ in range(4):
            eligible = np.nonzero(np.any(residual[:, :4],axis=1))[0]
            if not len(eligible):
                break
            score = -1
            for j in range(4):
                active = eligible[residual[eligible,j] != 0]
                if not len(active):
                    continue
                coeff = residual[:,j]
                lhs = residual[active,None,4:] * coeff[None,:,None]
                rhs = residual[None,:,4:] * coeff[active,None,None]
                zero = ~np.any((lhs-rhs) % P,axis=2)
                zero &= np.logical_or(coeff[None,:] != 0,~np.any(residual[None,:,4:],axis=2))
                scores = zero @ weight
                k = int(scores.argmax())
                if scores[k] > score:
                    score, pivot, winner = scores[k], j, active[k]
            ids.append(int(winner))
            multiplier = pow(int(residual[winner,pivot]),-1,P)
            residual = (residual - multiplier * residual[:,pivot,None] * residual[winner]) % P
            mask = sum(1 << int(i) for i in np.nonzero(~np.any(residual[:,4:],axis=1))[0])
            masks.setdefault(mask,tuple(sorted(ids)))
    return masks


def exact(full, ids):
    fit = basis(full[i] for i in ids)
    assert all(any(row[:4]) for row in fit)
    pivots = {next(i for i,x in enumerate(row) if x):row[4:] for row in fit}
    out = [[x-sum(row[j]*r[k] for j,r in pivots.items()) for k,x in enumerate(row[4:])]
           for row in full]
    return out


def directions(factors, mixed):
    rows = set(eye(6)) | {z[0] for f in factors if len(z := basis(f)) == 1}
    if mixed:
        for a,b in combinations(eye(6),2):
            for sign in (-1,1):
                rows.add(tuple(x+sign*y for x,y in zip(a,b)))
    return sorted(rows)


def verify(terms):
    actual = {}
    for term in terms:
        for (a,u),(b,v),(c,w) in product(*[[(i,x) for i,x in enumerate(s) if x] for s in term]):
            actual[a,b,c] = actual.get((a,b,c),0) + u*v*w
    target = {(4*i+j,4*j+k,4*k+i):1 for i,j,k in product(range(4), repeat=3)}
    assert {k:v for k,v in actual.items() if v} == target


def square_output(terms):
    return [(a,b,[c[4*j+i] for i in range(4) for j in range(4)]) for a,b,c in terms]


def search(path, starts=48, limit=0, mixed=False, output=None):
    ts = load(path)
    bs, cs = matrices(ts,6)
    us,vs = (directions(f,mixed) for f in (bs,cs))
    candidates = [(u,v) for u,v in product(us,vs) if not dot(u,v)]
    rng = random.Random(73)
    rng.shuffle(candidates)
    if limit:
        candidates = candidates[:limit]
    best = 0
    checked = 0
    for u,v in candidates:
        left, right = channels(u,v)
        b,c = features(bs,u,left),features(cs,v,right)
        first = choices(b,rng,starts)
        second = choices(c,rng,starts)
        for am, ai in first.items():
            for bm, bi in second.items():
                if (am | bm).bit_count() <= best:
                    continue
                checked += 1
                bb,cc = exact(b,ai),exact(c,bi)
                out = [(a,p,[q[4*i+j] for j in range(4) for i in range(4)])
                       for (a,_,_),p,q in zip(ts,bb,cc) if any(p) and any(q)]
                deleted = len(ts) - len(out)
                if deleted > best:
                    best = deleted
                    verify(out)
                    print(path.name, 'deleted',best,'kept',len(out),'u',u,'v',v,
                          'ids',ai,bi,flush=True)
                    if output is not None and (not output.exists() or
                                               len(json.loads(output.read_text())) > len(out)):
                        output.write_text(json.dumps(square_output(out),default=str)+'\n')
                    if len(out) <= 47:
                        return
    print(path.name, 'checked directions',len(candidates),'exact checks',checked,
          'best deleted',best,flush=True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('seed',type=Path)
    parser.add_argument('--starts',type=int,default=48)
    parser.add_argument('--limit',type=int,default=0)
    parser.add_argument('--mixed',action='store_true')
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    search(args.seed,args.starts,args.limit,args.mixed,args.output)
