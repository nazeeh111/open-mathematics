"""Partition active supply and request occurrences by their fraction of Q.

The requests remain whole.  A donor may be divided between pools.  The
first dynamic program chooses the cuts for each pool using the role
gradients at the old prices.  The second allocates a budget of new pool
names across widths.  The predicted gains are used only for search.
"""

from collections import Counter, defaultdict
from itertools import accumulate
from math import prod, sqrt
from types import SimpleNamespace as NS

import numpy as np
import pool_search as s

F = s.F


def uses(m):
    price, _ = s.prices(m, m.x, m.u)
    val, _ = m.act.pair(np.r_[m.x, m.u])
    h, k = m.blk.pair(val)
    shadow = np.roll(h, 5) @ k / np.where(val > 0, val, 1) / m.value
    X, U = [v.reshape(-1, 2) for v in (m.x, m.u)]
    supply = defaultdict(list)
    demand = defaultdict(list)

    def put(table, cost, key, k, prices):
        if not cost.any():
            return
        index = abs(k) - 1
        mass = prices[index] @ cost
        assert mass > 0.0
        table[index].append(
            NS(idx=key, frac=prices[index, 1] * cost[1] / mass, mass=mass, C=cost)
        )

    def collect(cost, key, loc, w):
        if len(w) == 1:
            return
        for j, k in enumerate(w):
            if j in loc or k > 18:
                continue
            C = np.zeros(2)
            for roles, wt in s.entries(s.shelf(w)).items():
                factor = cost[tuple(roles[i] for i in loc)] * wt
                C[roles[j]] += factor * prod(
                    X[abs(c) - 1, roles[t]]
                    for t, c in enumerate(w)
                    if t not in loc and t != j and c <= 18
                )
            put(demand, C, (*key, j), k, X)

    for g, menu in enumerate(m.menu):
        for r, (n, j, *w) in enumerate(menu):
            if j == -1:
                put(supply, (n / F) * price[g], (g, r, 0), w[0], U)
            else:
                collect((n / F) * price[g], (g, r), (j,), w)
    for h, grp in enumerate(m.pairs):
        a, b, c = shadow[m.start + 3 * h : m.start + 3 * h + 3]
        i, j, *w = grp["query"]
        collect(np.array([[a, a], [b, c]]), (-1 - h, 0), (i, j), w)
    for k in range(m.q):
        for data, p in [(supply, U), (demand, X)]:
            data[k].sort(key=lambda a: (a.frac, a.idx))
            assert (
                max(abs(sum(o.C for o in data[k]) * p[k] - m.b[2 * k : 2 * k + 2]))
                < 5.0e-11
            )
    return supply, demand


def pieces(src, req, k, minmass):
    # A request occurrence goes to a single pool. All fixed grouped occurrences
    # stay in the original pool. At a boundary, split at most one supply action.
    rsum = np.array([0.0] + list(accumulate(x.mass for x in req)))
    ssum = np.array([0.0] + list(accumulate(x.mass for x in src)))
    assert abs(ssum[-1] - rsum[-1]) < 1.0e-11
    fixed = [j for j, x in enumerate(req) if x.idx[0] < 0]
    idx = (
        [0]
        + [
            j
            for j in range(1, len(req))
            if (not fixed or not (min(fixed) < j <= max(fixed)))
            and req[j].frac - req[j - 1].frac > 2.0e-9
        ]
        + [len(req)]
    )
    # Prefix derivatives with supply cuts at the demand breakpoints.
    rsum[-1] = ssum[-1]
    R = np.cumsum([[0.0, 0.0]] + [e.C for e in req], axis=0)
    L = np.cumsum([[0.0, 0.0]] + [e.C for e in src], axis=0)

    def at(z):
        a = np.searchsorted(ssum, z, side="right") - 1
        return (
            L[a] if a == len(src) else L[a] + src[a].C * ((z - ssum[a]) / src[a].mass)
        )

    A = {i: at(rsum[i]) for i in idx}
    cost = {}
    for j in idx[1:]:
        for i in idx:
            if i >= j:
                break
            mass = rsum[j] - rsum[i]
            if (i, j) != (0, len(req)) and mass < minmass:
                continue
            left = A[j] - A[i]
            right = R[j] - R[i]
            norm = sqrt(left @ right)
            if norm < 0.9 * mass:
                continue
            x, u = left / norm, right / norm
            if min(min(u), min(x)) < 0.00001 or max(max(u), max(x)) > 1.9999:
                continue
            gain = 2 * (norm - mass)
            cost[i, j] = NS(
                g=gain,
                x=x,
                u=u,
                i=i,
                j=j,
                m=mass,
                isorig=bool(fixed and i <= fixed[0] < j),
            )
    assert abs(cost[0, len(req)].g) < 1.0e-10, (k, cost[0, len(req)].g)
    plan = {0: (0, ())}
    results = []
    for num in range(1, min(len(idx), 10)):
        nxt = {}
        for j in idx[1:]:
            ops = [
                (v + cost[i, j].g, seq + (cost[i, j],))
                for i, (v, seq) in plan.items()
                if (i, j) in cost
            ]
            if ops:
                nxt[j] = max(ops, key=lambda v: v[0])
        if len(req) not in nxt:
            break
        gain, seq = nxt[len(req)]
        if num == 1 or gain > results[-1].g + 2e-14:
            results.append(
                NS(k=k, num=num, g=gain, seq=seq, src=src, req=req, ss=ssum, rs=rsum)
            )
        plan = nxt
    return results


def budget(m, S, H, minmass=0.000023):
    options = [pieces(S[k], H[k], k, minmass) for k in range(m.q)]
    I = {0: (0, [])}
    for k, ls in enumerate(options):
        T = {}
        for n, (mass, seq) in I.items():
            for v in ls:
                a = n + v.num - 1
                if a <= 63 - m.q and (a not in T or T[a][0] < mass + v.g):
                    T[a] = mass + v.g, seq + [v]
        I = T
    return I


def assemble(m, sol):
    x, u, p = [list(np.array(z).reshape(-1, 2)) for z in (m.x, m.u)] + [list(m.parent)]
    updates = {}
    donors = defaultdict(list)
    for cfg in sol:
        if cfg.num == 1:
            continue
        root = max(cfg.seq, key=lambda t: (t.isorig, t.m))
        for e in cfg.seq:
            if e is root:
                k = cfg.k
                x[k] = e.x
                u[k] = e.u
                idx = k + 1 if k < 18 else -k - 1
            else:
                x.append(e.x)
                u.append(e.u)
                p.append(p[cfg.k])
                idx = -len(p)
            for task in cfg.req[e.i : e.j]:
                if task.idx[0] < 0:
                    assert e is root
                    continue
                updates[task.idx] = idx
            for h, act in enumerate(cfg.src):
                z = min(cfg.rs[e.j], cfg.ss[h + 1]) - max(cfg.rs[e.i], cfg.ss[h])
                if z < max(0.0, 1.0e-13 * act.mass):
                    continue
                donors[act.idx[:2]].append((idx, z / act.mass))
    ways = []
    for g, rows in enumerate(m.menu):
        rr = Counter()
        for r, (v, j, *w) in enumerate(rows):
            if j < 0 and (g, r) in donors:
                val = donors[g, r]
                assert abs(sum(c for _, c in val) - 1) < 1.0e-7
                for i, a in val:
                    rr[j, i] += round(v * a / 1.0e27) * 10**27
            else:
                for a in range(len(w)):
                    w[a] = updates.get((g, r, a), w[a])
                rr[j, *w] += v
        vals = sorted([[int(v), *j] for j, v in rr.items() if v > 0])
        max(vals)[0] += F - sum(v for v, *_ in vals)
        assert min(v for v, *_ in vals) > 0
        ways.append(vals)
    return np.array(p), ways, np.ravel(x), np.ravel(u)
