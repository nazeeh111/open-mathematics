"""Find and certify a replacement for one real unit sensor.

The search uses NumPy and SciPy. Only verify.py decides whether a candidate
and its upper bound constitute a proof. All rows are nonzero integer
directions. They need not have the same length.
"""
import argparse
from collections import deque
import gzip
from itertools import combinations
import json
import math
from pathlib import Path
from tempfile import NamedTemporaryFile

import numpy as np
from scipy.optimize import minimize
from verify import pivot_test, read, require, vector, verify


def save(file, obj):
    raw = (json.dumps(obj, separators=(',', ':'), allow_nan=False)+'\n').encode('utf-8')
    with NamedTemporaryFile(dir=file.parent, delete=False) as f:
        tmp = Path(f.name)
        f.write(gzip.compress(raw, mtime=0) if file.suffix == '.gz' else raw)
    tmp.replace(file)


def unit(x):
    a = np.asarray(x, dtype=float)
    result = a/np.linalg.norm(a, axis=-1, keepdims=True)
    require(np.isfinite(result).all(), 'cannot normalize input in floating point')
    return result


def rounded(x):
    return [round(float(t)*10**12) for t in unit(x)]


def score_record(fixed, last, idx, estimates, scale):
    """Locate the grid step even if the singular value is exactly on the grid."""
    i = int(np.argmin(estimates))
    lo = max(0, min(scale, math.floor(float(estimates[i])*scale)))
    def check(j, r):
        rows = [fixed[k] for k in idx[j]]
        if last is not None:
            rows.append(last)
        return pivot_test(rows, r, scale)
    for _ in range(12):
        if check(i, lo+1):
            lo += 1
        elif lo and (j := next((k for k in range(len(idx)) if not check(k, lo)), None)) is not None:
            i, lo = j, lo-1
        else:
            return dict(lo=lo, witness=idx[i].tolist())
    raise ArithmeticError('score estimate missed the exact grid')


def move(support, i, v):
    """One major step of the minimum norm point algorithm, with minor steps."""
    vectors, ids, w = support
    vectors, ids, w = np.vstack((vectors, v)), ids+[i], np.append(w, 0.)
    for _ in range(len(ids)):
        if len(ids) == 1:
            return vectors, ids, np.ones(1)
        y = np.linalg.lstsq((vectors[1:]-vectors[0]).T, -vectors[0], rcond=None)[0]
        q = np.hstack((1-y.sum(), y))
        if min(q) >= 0:
            return vectors, ids, q
        k = min((j for j in range(len(q)) if q[j] < 0), key=lambda j: w[j]/(w[j]-q[j]))
        w = np.maximum(0., w + (q-w)*(w[k]/(w[k]-q[k])))
        vectors, w = np.delete(vectors, k, axis=0), np.delete(w, k)
        ids.pop(k)
    raise ArithmeticError('failed to shrink support')


def integral_leaf(support):
    """Merge equal labels. Rounding is a proposal, verification is exact."""
    vectors, ids, weights = support
    sums = {}
    for i, v, w in zip(ids, vectors, weights, strict=True):
        if w > 1e-15:
            sums[i] = sums.get(i, 0) + w*v
    return [[int(i), *(round(float(x)*10**20) for x in y)] for i, y in sums.items()]


class Array:
    def __init__(self, fixed):
        require(type(fixed) is list and fixed and type(fixed[0]) is list, 'fixed rows')
        n, d = len(fixed), len(fixed[0])
        require(n >= d >= 2, 'need n >= d >= 2')
        for row in fixed:
            vector(row, d)
        self.fixed, self.d = fixed, d
        a = unit(fixed)
        self.old = np.array(list(combinations(range(n), d)))
        self.pre = np.linalg.svd(a[self.old], compute_uv=False)[:, -1]
        self.ids = np.array(list(combinations(range(n), d-1)))
        self.ds = a[self.ids]
        self.B = self.ds.transpose((0, 2, 1)) @ self.ds
        _, s, v = np.linalg.svd(self.ds)
        self.s, self.R = s, v[:, :-1]
        self.cap = int(s[:, -1].argmin())
        z = v[:, -1]
        orientation = np.linalg.slogdet(np.concatenate((self.ds, z[:, None]), axis=1))[0]
        self.normal = z * orientation[:, None]

    def values(self, x):
        column = np.broadcast_to(unit(x), (len(self.ds), 1, self.d))
        return np.linalg.svd(np.concatenate((self.ds, column), axis=1),
                             compute_uv=False)[:, -1]

    def refine(self, x):
        """Local improvement is optional. A failed step cannot lower the incumbent."""
        x = unit(x)
        low = float(self.values(x).min())
        def constraints(y):
            v = y[:-1]
            eig, vec = np.linalg.eigh(self.B + np.outer(v, v))
            residual = np.append(eig[:, 0]-y[-1], 1-v@v)
            normal = vec[:, :, 0]
            jac = np.column_stack((2*(normal@v)[:, None]*normal, -np.ones(len(eig))))
            jac = np.vstack((jac, np.append(-2*v, 0.)))
            return residual, jac
        out = minimize(lambda a: -a[-1], np.append(x, low**2),
                       jac=lambda a: np.append(np.zeros(self.d), -1.),
                       constraints={'type': 'ineq', 'fun': lambda a: constraints(a)[0],
                                    'jac': lambda a: constraints(a)[1]},
                       method='SLSQP', options={'ftol': 2e-14, 'maxiter': 120})
        if np.isfinite(out.x).all() and np.linalg.norm(out.x[:-1]) > .5:
            y = unit(out.x[:-1])
            if float(self.values(y).min()) > low:
                return y
        return x

    def search(self, t, nodes, checkpoint=None, budget=None):
        """Give an improving direction or cover all prescribed sign branches.

        nodes can be a partial preorder record at this threshold. Entire finished
        subtrees are skipped on resumption. A final checker still reads every leaf.
        """
        if self.s[self.cap, -1] <= t:
            return None, {'cap': self.ids[self.cap].tolist()}
        inv = 1/(self.s**2 - t*t)
        C = (self.R.transpose((0, 2, 1))*inv[:, None, :]) @ self.R
        return hull(self.normal, C, t, self.cap, nodes, checkpoint, budget)


def hull(N, C, t, first, nodes, checkpoint=None, budget=None):
    """Solve signed tests |N_i x| > t sqrt(1+x' C_i x). Fix the first sign."""
    signs = np.zeros(len(N))
    previous = deque(nodes)
    nodes.clear()
    limit = len(previous)+budget if budget is not None else None

    def next_node(item):
        nodes.append(item)
        if checkpoint is not None and (len(nodes) % 2048 == 0 or len(nodes) == limit):
            checkpoint()
        if len(nodes) == limit:
            raise InterruptedError('node budget reached, run again with the same checkpoint')

    def visit(i, side, support):
        signs[i] = side
        if previous:
            item = previous.popleft()
            nodes.append(item)
            if type(item) is list:
                signs[i] = 0
                return None
            k = item
        else:
            for _ in range(1500):
                v, _, w = support
                b = w@v
                norm = np.linalg.norm(b)
                if norm < 1-1e-12:
                    next_node(integral_leaf(support))
                    signs[i] = 0
                    return None
                x = b/norm
                z = C@x
                root = np.sqrt(1 + z@x)
                height = (N@x)/t
                error = np.where(signs, (signs*height-root)*root, np.inf)
                k = int(error.argmin())
                if error[k] < -1e-11:
                    new = N[k]*(signs[k]*root[k]/t) - z[k]
                    support = move(support, k, new)
                    continue
                free = np.where(signs, np.inf, (np.abs(height)-root)*root)
                k = int(free.argmin())
                if free[k] >= -1e-11:
                    return x
                next_node(k)
                break
            else:
                raise ArithmeticError('hull search stalled, try a coarser scale')
        require(type(k) is int and 0 <= k < len(N) and not signs[k], 'checkpoint split')
        # Keep the negative subtree first. The current support gives a warm start.
        for value in (-1, 1):
            y = visit(k, value, support)
            if y is not None:
                return y
        signs[i] = 0
        return None

    y = visit(first, 1, (N[first:first+1]/t, [first], np.ones(1)))
    require(not previous, 'trailing checkpoint data')
    return (y, None) if y is not None else (None, {'root': first, 'nodes': nodes})


def solve(problem, scale=10**7, goal='all', resume=None, budget=None):
    """Return a verified interval at most two grid steps wide."""
    require(type(scale) is int and 10 <= scale <= 10**12 and goal in ('all', 'including'),
            'scale in [10,10^12] and goal all or including required')
    require(budget is None or (type(budget) is int and budget > 0 and resume is not None),
            'a positive node budget needs a checkpoint path')
    rows, initial = problem['fixed'], problem['initial']
    arr = Array(rows)
    vector(initial, arr.d)
    old = score_record(rows, None, arr.old, arr.pre, scale)
    def grid(x):
        return score_record(rows, x, arr.ids, arr.values(x), scale)
    before = grid(initial)
    base = dict(format='bw-completion-v1', fixed=rows, initial=initial, scale=scale,
                goal=goal, old=old, before=before)
    prefix = []
    saved = read(resume) if resume is not None and resume.exists() else None
    if saved is not None:
        require(saved['base'] == base, 'checkpoint describes another problem')
        x, prefix = saved['added'], saved['nodes']
        vector(x, arr.d)
    else:
        x = initial
        if (goal == 'including' or old['lo'] > before['lo']+1) and arr.s[arr.cap, -1] > 1e-14:
            for seed in (initial, arr.normal[arr.cap]):
                proposed = rounded(arr.refine(seed))
                if arr.values(proposed).min() > arr.values(x).min():
                    x = proposed
    after = grid(x)
    for _ in range(500):
        lo = after['lo'] if goal == 'including' else min(old['lo'], after['lo'])
        t = min(lo+2, scale+1)
        if saved is not None:
            require(saved['upper'] == t and saved['root'] == arr.cap, 'stale threshold or root')
            saved = None

        def checkpoint():
            if resume is not None:
                save(resume, dict(base=base, upper=t, added=x, root=arr.cap, nodes=prefix))

        if goal == 'all' and old['lo']+1 <= t:
            proof, t = {'kind': 'fixed'}, old['lo']+1
        else:
            checkpoint()
            y, proof = arr.search(t/scale, prefix, checkpoint, budget)
            if y is not None:
                possible = [rounded(y), rounded(arr.refine(y))]
                x = max(possible, key=lambda q: arr.values(q).min())
                after = grid(x)
                require(after['lo'] > lo, 'no verified progress, reduce scale')
                prefix = []
                continue
        out = dict(base, added=x, after=after, upper=t, proof=proof)
        result = verify(out)
        require(result['upper']-result['lower'] <= 2 and result['lower'] >= result['start'],
                'output does not certify an improvement or tie within two grid steps')
        return out
    raise ArithmeticError('too many incumbent changes, try a coarser scale')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('problem', type=Path, help='JSON with fixed (rows) and initial (one row)')
    p.add_argument('output', type=Path, help='certificate in .json or .json.gz')
    p.add_argument('--goal', choices=['all', 'including'], default='all',
                   help='count all d-row blocks or only those including the replacement')
    p.add_argument('--scale', type=int, default=10**7)
    p.add_argument('--resume', type=Path, help='checkpoint at completed branches')
    p.add_argument('--budget', type=int, help='pause after this many new nodes at a threshold')
    args = p.parse_args()
    files = [p.resolve() for p in (args.problem, args.output, args.resume) if p is not None]
    require(len(files) == len(set(files)), 'input, output and checkpoint must be distinct')
    require(not args.output.exists(), 'choose a fresh output file')
    try:
        cert = solve(read(args.problem), args.scale, args.goal, args.resume, args.budget)
    except InterruptedError as exc:
        p.exit(2, str(exc)+'\n')
    save(args.output, cert)
    print(verify(read(args.output)))


if __name__ == '__main__':
    main()
