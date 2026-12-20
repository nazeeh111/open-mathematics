#!/usr/bin/env python3
"""Search the ordinary policies with an arbitrary number of labelled pools.

The objective is evaluated at the seed rate. The component orders, paired
requests and physical tables stay fixed. Every proposal must then pass
the integer tests in partition.py and an independent reconstruction.
"""

import argparse
from collections import Counter, defaultdict
from copy import deepcopy
from functools import cache
import hashlib
import json
from math import floor, prod, fsum
from pathlib import Path
import sys
import warnings

import numpy as np
import scipy
from scipy.optimize import linprog, root, OptimizeWarning
from scipy.sparse import csc_matrix, vstack

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import optimize as opt
from search import Monomials, PROB as F

if not __debug__:
    raise RuntimeError("assertions required")


def start(seed):
    global frame, private, labels, allow, lists, parent, W, qn, flat, allowed, LOCAL
    global words, code, layout, rate, grouped, size, plan, books, seed_t
    plan = seed
    opt.setup(plan, True)
    seed_t = opt.base
    words, code, layout = opt.rows.right, opt.rows.code, opt.rows.layout
    grouped, size = opt.grouped, opt.size
    rate = opt.basepoly(seed_t)
    frame = opt.sc.function(opt.rows, seed_t).transpose(1, 0, 2)
    private = opt.local(seed_t)
    labels = list(opt.rows.labels)
    allow = opt.types_allowed
    lists = {(n, end): opt.rowset(n, end) for n in (2, 3, 4) for end in (False, True)}
    parent = np.array([*range(18), *[k - 1 for k in plan["split"]]])
    W = parent % 9
    qn = len(parent)
    flat = [*range(1, 19), *range(-19, -qn - 1, -1), *range(19, 19 + len(private))]
    allowed = np.array([allow[i] for i in W] + allow[18:])
    LOCAL = np.r_[frame, np.stack([private, np.zeros_like(private)], axis=1)]
    entries.cache_clear()
    books = {
        w: {g: opt.sc.lookup(poly, seed_t) for g, poly in table.items()}
        for w, table in opt.rows.singleton.items()
    }


@cache
def entries(keys):
    if keys in books:
        return books[keys]
    assert not (len(keys) == 4 and not allow[keys[2] - 1])
    v = np.zeros((2,) * len(keys))
    for row in lists[len(keys), keys[-1] > 18]:
        val = 1.0
        for c, h in zip(keys, row):
            val = np.multiply.outer(
                val,
                [1.0, 0.0] if h == "*" else LOCAL[c - 1 if c < 19 else c - 10, :, labels.index(h)],
            )
        v += val
    return {g: v[g] for g in np.ndindex(v.shape) if v[g] > 0}


class Extra:
    def __getitem__(self, k):
        return entries(k)


def shelf(w):
    return (
        tuple(w) if len(w) == 1 else tuple(int(W[abs(c) - 1] + 1) if c <= 18 else int(c) for c in w)
    )


def prices(m, x, u, unique=False):
    v, j = m.act.pair(np.r_[x, u])
    l, k = m.blk.pair(v)
    score = l[:5] @ l[5:]
    sh = (np.roll(l, 5) @ k) / np.where(v > 0, v, 1) / score
    charge = (sh[m.start :] @ j[m.start :, : m.n]).reshape(-1, 2).sum(axis=1)
    costs = np.zeros((len(m.menu), 2))
    for row, (_, group, tags) in enumerate(words):
        for side in (0, 1):
            if side and row in grouped:
                continue
            for ix, (_, k, a) in enumerate(tags):
                klass = code[row][ix] + side * size
                q = rate[side, row] * (l[layout[group] + 5] if not side else l[group]) / score
                if len(tags) > 1:
                    q *= v[2 * m.ids[code[row][1 - ix] + side * size] + tags[1 - ix][2]]
                costs[klass, a] += q
    check = np.zeros((len(m.unique), 2))
    np.add.at(check, m.ids, costs)
    mask = v[: m.start] > 0
    observed = check.ravel()
    assert abs(observed[mask] - sh[: m.start][mask]).max() < 2e-11
    assert np.all(sh[: m.start][~mask] == 0)
    for iz in np.flatnonzero((~mask) & (observed > 1.0e-15))[:4]:

        def moved(d):
            w = v.copy()
            w[iz] += d
            h = m.blk.pair(w)[0]
            return h[:5] @ h[5:] / score

        assert abs((moved(0.0001) - moved(-0.0001)) / 0.0002 - observed[iz]) < 1e-9
    print("zero roles with positive derivative", np.sum((~mask) & (observed > 1.0e-15)), flush=True)
    return (check if unique else costs), charge


def weighted(x, u, item):
    j, *w = item
    if j < 0:
        return u[abs(w[0]) - 1]
    out = np.zeros(2)
    for g, v in entries(shelf(w)).items():
        out[g[j]] += v * prod(x[abs(k) - 1, g[ix]] for ix, k in enumerate(w) if ix != j and k <= 18)
    return out


class MenuBank:
    def __init__(self, x):
        self.slots = []
        x = x.reshape(qn, 2)
        val = np.vstack([np.einsum("abr,ab->ar", frame[W], x), private])
        m = len(flat)
        self.m = m
        count = 0
        for n in [2, 3, 4]:
            idx = np.indices((m,) * (n - 1), dtype=np.int16)
            lens = (idx < qn).sum(axis=0).ravel().astype(np.int8)
            for a in range(n):
                mat = np.zeros((len(labels),) + (m,) * (n - 1))
                split = n == 4 and a < 3
                for local in [True, False] if split else [False]:
                    for row in lists[n, local]:
                        seq = [
                            np.ones(m) if z == "*" else val[:, labels.index(z)]
                            for i, z in enumerate(row)
                            if i != a
                        ]
                        if split:
                            seq[-1] = seq[-1] * ((np.arange(m) >= qn) == local)
                        cur = seq[0]
                        for v in seq[1:]:
                            cur = np.multiply.outer(cur, v)
                        mat[labels.index(row[a])] += cur
                if n == 4 and a != 2:
                    sub = [slice(None)] * n
                    sub[3 - int(a < 2)] = ~allowed
                    mat[tuple(sub)] = 0
                self.slots.append(
                    (a, n, count, count + len(lens), lens, mat.reshape(len(labels), -1))
                )
                count += len(lens)
        self.demand = np.concatenate([s[4] for s in self.slots])
        self.alg = np.concatenate([s[5] for s in self.slots], axis=1)
        self.slots = [s[:4] for s in self.slots]
        self.groups = [np.flatnonzero(self.demand == n) for n in range(4)]

    def note(self, idx, k):
        for j, n, a, b in self.slots:
            if idx < b:
                r = idx - a
                w = []
                for _ in range(n - 1):
                    r, v = divmod(r, self.m)
                    w.append(flat[int(v)])
                w.reverse()
                w.insert(j, k)
                return (j, *w)
        raise IndexError

    def fetch(self, k, slopes, limit):
        score = frame[k - 1] @ self.alg
        slopes = sorted(set(slopes))
        choices = set()
        for ix in self.groups:
            sub = score[:, ix]
            pick = set()
            for a in slopes:
                t = sub[0] * (1 - a) + sub[1] * a
                pick.update(np.argpartition(-t, limit - 1)[:limit])
            choices.update(ix[list(pick)])
        return {self.note(i, k): score[:, i] for i in sorted(choices)}


def lp(m, x, u, limit=5, restrict=False, unique=False):
    scope = m.unique if unique else m.menu
    cost, fixed = prices(m, x, u, unique)
    val, b, d = m.data(x, u)
    budget = b.reshape(-1, 2).sum(axis=1)
    x, u = x.reshape(-1, 2), u.reshape(-1, 2)
    batches = defaultdict(list)
    hold = []
    for g, acts in enumerate(scope):
        if not cost[g].sum():
            hold.append(g)
            continue
        n, j, *w = acts[0]
        width = int(W[abs(w[0]) - 1] + 1) if j < 0 else (abs(w[j]) - 1) % 9 + 1
        batches[width].append(g)
    cols = []
    earn = []
    pressure = []
    upper = 0
    if not restrict:
        bank = MenuBank(x)
    for k, gs in batches.items():
        asks = [g for g in gs if scope[g][0][1] >= 0]
        options = {(-1, flat[i]): u[i] for i in range(qn) if W[i] == k - 1}
        if asks and not restrict:
            for a, v in bank.fetch(k, [cost[g, 1] / cost[g].sum() for g in asks], limit).items():
                assert abs(weighted(x, u, a) - v).max() < 5e-13, (a, v)
                options[a] = v
            for t in (-k, k, k + 9):
                if t != 10 and (t,) in books:
                    options[0, t] = weighted(x, u, (0, t))
        for g in gs:
            for n, *a in scope[g]:
                a = tuple(a)
                options.setdefault(a, weighted(x, u, a))
                if a[0] >= 0 and restrict and len(a) > 2:
                    for ix, x0 in enumerate(a[1:]):
                        if ix == a[0]:
                            continue
                        for p0 in flat:
                            z = (*a[: ix + 1], p0, *a[ix + 2 :])
                            if len(z) == 5 and not allow[shelf(z[1:])[2] - 1]:
                                continue
                            options.setdefault(z, weighted(x, u, z))
        acts = list(options)
        table = np.array([options[a] for a in acts])
        is_supply = np.array([a[0] < 0 for a in acts])
        use = np.zeros((len(acts), qn))
        for i, (j, *w) in enumerate(acts):
            if j < 0:
                use[i, abs(w[0]) - 1] = -1
            else:
                for z, v in enumerate(w):
                    if z != j and v <= 18:
                        use[i, abs(v) - 1] += 1
        counts = use.sum(axis=1)
        lookup = {a: i for i, a in enumerate(acts)}
        for g in gs:
            allowed = np.where(is_supply == (scope[g][0][1] < 0))[0]
            v = table @ cost[g]
            current = fsum(n / F * v[lookup[tuple(a)]] for n, *a in scope[g])
            include = {lookup[tuple(a)] for n, *a in scope[g]}
            for z in (-0.0007, 0.0, 0.0007):
                merit = v[allowed] * (1 + z * counts[allowed])
                include.update(allowed[np.argsort(-merit)[:limit]])
            upper += max(v[allowed]) - current
            for j in sorted(include):
                cols.append((g, acts[j]))
                earn.append(v[j] - current)
                pressure.append(v[j] * use[j])
    for g in hold:
        cols.append((g, ()))
        earn.append(0)
        pressure.append(np.zeros(qn))
    length = len(cols)
    A = csc_matrix(
        (np.ones(length), ([g for g, _ in cols], range(length))), shape=(len(scope), length)
    )
    B = np.array(pressure).T * 1e4
    c = -np.asarray(earn) * 1e11
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore", category=OptimizeWarning)
        result = linprog(
            c,
            A_eq=vstack([A, B], format="csc"),
            b_eq=np.r_[np.ones(len(scope)), -1e4 * fixed],
            A_ub=csc_matrix(np.minimum(B, 0)),
            b_ub=-1000 * budget,
            method="highs",
            options={
                "threads": 1,
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-8,
            },
        )
    if not result.success:
        raise RuntimeError(result.message)
    values = [[] for _ in scope]
    for (g, a), prob in zip(cols, result.x):
        if prob > 1e-9 and a:
            values[g].append([round(float(prob) * 1e15) * 10**27, *a])
    for g in hold:
        values[g] = deepcopy(scope[g])
    for a in values:
        max(a)[0] += F - sum(z[0] for z in a)
        assert min(z[0] for z in a) > 0
        a.sort()
    print(
        "LP",
        length,
        "objective",
        -result.fun / 1e11,
        "unconstrained",
        upper,
        "choices",
        len(functions(values)[0]),
        "mix",
        sum(len(a) - 1 for a in values),
        "bind",
        np.sum(result.ineqlin.residual < 1.0e-8),
        flush=True,
    )
    return ([values[g] for g in m.ids] if unique else values), -result.fun / 1e11


def functions(ways):
    unique = []
    used = {}
    row = []
    for m in ways:
        h = tuple(map(tuple, m))
        if h not in used:
            used[h] = len(unique)
            unique.append(m)
        row.append(used[h])
    return unique, row


class Model:
    def __init__(self, menu, bb=None, R=None):
        self.parent = parent
        self.menu = menu
        self.pairs = plan["couplings"]
        if bb is None:
            bb = Extra()
        if R is None:
            R = rate
        self.q = len(self.parent)
        n = self.q * 2
        self.n = n
        unique, ids = functions(self.menu)
        self.unique = unique
        self.ids = ids
        first = 2 * len(unique)
        self.start = first

        def bank(seq):
            if len(seq) == 1:
                return bb[tuple(seq)]
            return bb[tuple(((self.parent[abs(k) - 1]) % 9 + 1) if k <= 18 else k for k in seq)]

        def routes(loc, seq, b):
            return [2 * (abs(k) - 1) + b[i] for i, k in enumerate(seq) if i not in loc and k <= 18]

        def operations():
            for c, m in enumerate(unique):
                for count, j, *w in m:
                    if j == -1:
                        for a in (0, 1):
                            yield 2 * c + a, count / F, [n + 2 * (abs(w[0]) - 1) + a]
                    else:
                        for b, v in bank(w).items():
                            yield 2 * c + b[j], v * (count / F), routes((j,), w, b)
            for h, item in enumerate(self.pairs):
                i, j, *w = item["query"]
                for b, v in bank(w).items():
                    yield first + 3 * h + (1 + b[j] if b[i] else 0), v, routes((i, j), w, b)

        def terms():
            seen = defaultdict(float)
            for i, (_, b, tags) in enumerate(words):
                for f in (0, 1):
                    j = b + 5 if f else layout[b]
                    if f and i in grouped:
                        h, r = grouped[i]
                        coord = (first + 3 * h + r,)
                    else:
                        coord = tuple(
                            2 * ids[code[i][k] + f * size] + a for k, (_, _, a) in enumerate(tags)
                        )
                    seen[j, coord] += R[f, i]
            for (j, coord), v in seen.items():
                yield j, v, coord

        count = first + 3 * len(self.pairs)
        self.act = Monomials(2 * n, count, operations())
        self.blk = Monomials(count, 10, terms())

    def data(self, x, u):
        v, j = self.act.pair(np.r_[x, u])
        h, k = self.blk.pair(v)
        score = h[:5] @ h[5:]
        grads = ((np.roll(h, 5) @ k) / np.where(v > 0, v, 1)) @ j / score
        return score, grads[self.n :], grads[: self.n]

    def solve(self, prior=None):
        def run(w):
            x, u = np.exp(w).reshape(2, -1)
            value, b, d = self.data(x, u)
            m = (b[::2] + b[1::2]).repeat(2)
            return np.r_[np.log(d / b), np.log(x * u * m / b)]

        assert prior is not None
        r = root(run, np.log(np.r_[prior[0], prior[1]]), tol=1e-11)
        self.err = np.max(abs(r.fun))
        self.x, self.u = np.exp(r.x).reshape(2, -1)
        self.value, self.b, self.d = self.data(self.x, self.u)
        print(
            "q",
            self.q,
            "choices",
            len(self.unique),
            "score",
            self.value,
            "min",
            min(self.b),
            "err",
            self.err,
            "calls",
            r.nfev,
            flush=True,
        )
        if not self.err < 1.0e-8:
            raise ValueError(r.message)
        return self.x, self.u

    def plan(self, units):
        ans = deepcopy(plan)
        ans.update(
            numerator=int(units) * 10**18,
            x=[round(z * 10**15) * 10**15 for z in self.x],
            u=[round(z * 10**15) * 10**15 for z in self.u],
            policies=self.unique,
            couplings=self.pairs,
            split=[int(k) + 1 for k in self.parent[18:]],
        )
        ans["left"], ans["tags"] = [
            [[self.ids[c + f * size] for c in tags] for tags in code] for f in (0, 1)
        ]
        assert (
            len(self.unique) + len(self.pairs) <= 192
            and min(ans["x"] + ans["u"]) > 0
            and max(ans["x"] + ans["u"]) < 2 * 10**30
        )
        return ans


class Mix(Model):
    def __init__(self, menu, bb=None, R=None):
        super().__init__(menu, bb=bb, R=R)
        if bb is None:
            bb = Extra()
        self.groups = []
        self.lists = []
        weights = []

        def add(g, m, w, local):
            if len(w) == 1:
                return bb[tuple(w)]
            return bb[tuple(int((self.parent[abs(k) - 1]) % 9) + 1 if k <= 18 else k for k in w)]

        for g, m in enumerate(self.unique):
            L = []
            for b, (n, j, *w) in enumerate(m):
                a = len(self.lists)
                self.lists.append((g, b))
                d = 2 if j < 0 else sum(v > 0 for v in add(g, m, w, j).values())
                weights.extend([a] * d)
                L.append(n / F)
            self.groups.append(np.arange(len(self.lists) - len(L), len(self.lists)))
        self.p0 = np.array([self.unique[g][b][0] / F for g, b in self.lists] + [1.0])
        self.terms = np.array(weights + [-1] * (len(self.act.weights) - len(weights)), int)
        self.val = self.act.weights / self.p0[self.terms]

    def data3(self, x, u, w):
        self.act.weights = self.val * w[self.terms]
        v, j = self.act.pair(np.r_[x, u])
        l, k = self.blk.pair(v)
        score = l[:5] @ l[5:]
        row = (np.roll(l, 5) @ k) / np.where(v != 0, v, 1)
        g = row @ j / score
        self.act.weights = self.val
        delta = np.bincount(
            self.terms.clip(0),
            weights=self.act.values(np.r_[x, u]) * row[self.act.keys] * (self.terms >= 0),
            minlength=len(w),
        )
        return score, g[self.n :], g[: self.n], delta / score

    def tune(self, x, u, mode="both", iterate=9, check=True):
        score, b, d, dp = self.data3(x, u, self.p0)
        keep = []
        for g, sub in enumerate(self.groups):
            if len(sub) < 2:
                continue
            src = self.unique[g][0][1] == -1
            if mode == "supply" and not src or mode == "request" and src:
                continue
            if min(dp[sub]) < 1e-14:
                print("ignoring empty", g, dp[sub], flush=True)
                continue
            keep.append(sub)

        def variation():
            return max(abs(dp[a] / dp[sub[0]] - 1) for sub in keep for a in sub)

        if not keep:
            return
        print(
            "initial",
            mode,
            score,
            "variations",
            variation(),
            len(keep),
            "err",
            max(abs(np.log(b / d))),
            flush=True,
        )
        w = self.p0.copy()
        if check:
            for sub in sorted(keep, key=lambda sub: max(dp[sub]) - min(dp[sub]), reverse=True)[:4]:
                h = min(1e-4, w[sub].min() / 2)
                if h < 1e-6:
                    continue
                ww = w.copy()
                ww[sub[0]] -= h
                ww[sub[1]] += h
                q = self.data3(x, u, ww)[0]
                ww[sub[0]] += 2 * h
                ww[sub[1]] -= 2 * h
                z = self.data3(x, u, ww)[0]
                assert abs((q - z) / (2 * h * score) - (dp[sub[1]] - dp[sub[0]])) < 2e-9
            print("centered derivative checks passed", flush=True)
        for iteration in range(iterate):
            ref = [sub[np.argmax(w[sub])] for sub in keep]
            ia = np.array([i for sub, main in zip(keep, ref) for i in sub if i != main], int)
            ib = np.array([main for sub, main in zip(keep, ref) for i in sub if i != main], int)

            def unpack(z):
                X, U = np.exp(z[: 2 * self.n]).reshape(2, -1)
                W = w.copy()
                W[ia] = z[2 * self.n :]
                W -= np.bincount(ib, weights=W[ia] - w[ia], minlength=len(W))
                return X, U, W

            def fun(z):
                X, U, W = unpack(z)
                val, B, D, F = self.data3(X, U, W)
                M = (B[::2] + B[1::2]).repeat(2)
                if not np.all(B > 0) or not np.all(D > 0):
                    return np.full(len(z), 1e3)
                return np.r_[np.log(D / B), np.log(X * U * M / B), (F[ia] - F[ib]) / dp[ib]]

            sol = root(fun, np.r_[np.log(x), np.log(u), w[ia]], tol=1e-11)
            X, U, W = unpack(sol.x)
            ss, bb, dd, ff = self.data3(X, U, W)
            err = np.max(abs(sol.fun))
            print(
                "trial",
                iteration,
                len(ia),
                ss,
                "minW",
                min(W),
                "err",
                err,
                "calls",
                sol.nfev,
                "negative probabilities",
                sum(W < 0),
                flush=True,
            )
            if not np.isfinite(err) or err > 1e-7 or not np.isfinite(W).all():
                return
            # Coordinates previously fixed at zero stay feasible. Only
            # a strictly negative destination limits the line segment.
            bad = W < 0
            if not bad.any():
                return X, U, W, ss
            frac = np.min(w[bad] / (w[bad] - W[bad]))
            if not 0 < frac <= 1:
                return
            x, u = x + frac * (X - x), u + frac * (U - u)
            w = w + frac * (W - w)
            w[w < 1e-10] = 0
            keep = [sub[w[sub] > 0] for sub in keep if np.count_nonzero(w[sub]) > 1]
        return

    def reduced(self, w):
        act = deepcopy(self.unique)
        for i, (g, b) in enumerate(self.lists):
            act[g][b][0] = round(w[i] * 1e15) * 10**27
        for g, l in enumerate(act):
            act[g] = [r for r in l if r[0] > 0]
            best = max(act[g])
            best[0] += F - sum(r[0] for r in act[g])
        return [act[i] for i in self.ids]


def mix(a, b, f):
    out = []
    for left, right in zip(a, b):
        vals = Counter()
        for y, t in [(left, 1 - f), (right, f)]:
            for n, *j in y:
                vals[tuple(j)] += n * t
        counts = sorted([[round(x / 1e27) * 10**27, *k] for k, x in vals.items() if x >= 1e30])
        max(counts)[0] += F - sum(a[0] for a in counts)
        out.append(counts)
    return out


def balanced(menu, x, u, bank=None, table=None):
    m = Model(menu, bank, table)
    m.solve((x, u))
    assert max(m.x.max(), m.u.max()) < 2.0
    return m


def advance(m, limit, restrict):
    # Require a gain after re-solving both sets of role prices.
    update, g = lp(m, m.x, m.u, limit=limit, restrict=restrict)
    if g < 1e-14:
        return m
    for eta in [1.0, 0.5, 0.25, 0.125, 0.0625, 0.03, 0.01, 0.003]:
        trial = update if eta == 1.0 else mix(m.menu, update, eta)
        if len(functions(trial)[0]) + len(m.pairs) > 192:
            continue
        try:
            q = balanced(trial, m.x, m.u)
        except (ValueError, FloatingPointError, OverflowError):
            continue
        if q.value > m.value + g * eta * 0.05:
            return q
    return m


def refine(m):
    # Inside the current support solve for the active probabilities
    # together with the prices. Keep the solution only after rounding
    # every probability and recomputing the role balances.
    model = Mix(m.menu)
    result = model.tune(m.x, m.u)
    if result is None:
        return m
    x, u, w, score = result
    proposed = model.reduced(w)
    q = balanced(proposed, x, u)
    assert abs(q.value - score) < 1e-10
    return q if q.value > m.value else m


def offer(m):
    # Regenerate all the physical polynomials at the proposed threshold.
    instructions = [[[n, i, *shelf(w)] for n, i, *w in pol if i >= 0] for pol in m.unique]
    instructions.extend([[[F, g["query"][1], *shelf(g["query"][2:])]] for g in m.pairs])
    t = seed_t + (m.value - 1) / 98.0
    for attempt in range(7):
        units = floor(t * 1e12) - int(attempt > 0)
        t = units / 1e12
        bank = opt.profiles(opt.rows, t, instructions)
        q = balanced(m.menu, m.x, m.u, bank, opt.basepoly(t))
        if 5e-12 < q.value - 1 < 2.1e-10:
            if units * 10**18 <= plan["numerator"]:
                raise ArithmeticError("no improvement")
            return q.plan(units)
        t += (q.value - 1) / 98.0
    raise ArithmeticError("insufficient margin")


def write_new(file, obj):
    raw = json.dumps(obj, default=lambda z: z.item(), separators=(",", ":")) + "\n"
    if file.exists():
        assert file.read_text() == raw
    else:
        tmp = file.with_suffix(".part")
        tmp.write_text(raw)
        tmp.replace(file)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--seed", type=Path, default=ROOT / "consolidated-plan.json")
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--keep", type=int, default=8)
    parser.add_argument("--neighbors", action="store_true", help="use only one-partner changes")
    parser.add_argument("--refine", action="store_true", help="tune simplex weights after a step")
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    assert 0 < args.keep <= 100 and args.rounds >= 1
    dest = args.directory
    dest.mkdir(parents=True, exist_ok=True)
    files = [
        args.seed,
        Path(__file__),
        ROOT / "slots.json",
        ROOT / "labels-plan.json",
        ROOT.parent / "marks" / "ingredients.json.gz",
        *[
            ROOT / f
            for f in (
                "optimize.py",
                "search.py",
                "slots.py",
                "labels.py",
                "bilateral.py",
                "leafdag.py",
            )
        ],
        *[ROOT.parent / "marks" / f for f in ("raw.py", "program.py", "geometry.py", "flow.py")],
    ]
    stamp = dict(
        keep=args.keep,
        neighbors=args.neighbors,
        refine=args.refine,
        numpy=np.__version__,
        scipy=scipy.__version__,
        inputs=[hashlib.sha256(f.read_bytes()).hexdigest() for f in files],
    )
    write_new(dest / "inputs.json", stamp)
    current = plan0 = json.loads(args.seed.read_bytes())
    completed = 0
    score = 0.0
    for i in range(args.rounds):
        fn = dest / ("round-%04d.json" % i)
        if not fn.exists():
            break
        rec = json.loads(fn.read_bytes())
        assert (
            rec["prior"] == hashlib.sha256(json.dumps(current, sort_keys=True).encode()).hexdigest()
        )
        current = rec["plan"]
        score = rec["score"]
        print("resume", i, score, flush=True)
        completed += 1
    if completed == args.rounds and not args.emit:
        return
    if completed and rec["stationary"] and not args.emit:
        return
    start(plan0)
    state = opt.initial(current)
    m = balanced(state["menu"], np.asarray(state["x"]), np.asarray(state["u"]))
    if completed:
        assert abs(m.value - score) < 1e-10
    for i in range(completed, args.rounds):
        if i and rec["stationary"]:
            break
        n = advance(m, args.keep, args.neighbors)
        if args.refine:
            n = refine(n)
        stationary = n.value <= m.value + 5e-15
        rec = dict(
            prior=hashlib.sha256(json.dumps(current, sort_keys=True).encode()).hexdigest(),
            plan=n.plan(plan0["numerator"] // 10**18),
            score=n.value,
            stationary=stationary,
        )
        write_new(dest / ("round-%04d.json" % i), rec)
        current = rec["plan"]
        print(
            "saved",
            i,
            n.value,
            "change",
            n.value - m.value,
            "unchanged" if stationary else "",
            flush=True,
        )
        m = n
        completed = i + 1
    if args.emit:
        if m.value - 1 < 1e-10:
            print("no proposal", flush=True)
            return
        try:
            trial = offer(m)
        except ArithmeticError:
            print("no proposal with adequate margin", flush=True)
            return
        ref = dest / ("trial-%04d.json" % (completed - 1))
        write_new(ref, trial)
        print("candidate only", ref, trial["numerator"], flush=True)


if __name__ == "__main__":
    main()
