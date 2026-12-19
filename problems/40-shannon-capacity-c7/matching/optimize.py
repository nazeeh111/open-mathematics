#!/usr/bin/env python3
"""Resume the two-sided numerical search on the certified physical rows.

This only proposes plans. The independent integer verifiers determine
whether a plan is valid. The input plan fixes the library of private codes.
"""

import argparse
from collections import defaultdict, Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
import math
from pathlib import Path
import warnings

import numpy as np
from scipy.optimize import OptimizeWarning, linprog, root
from scipy.sparse import csc_matrix, vstack

import search as sc
from raw import times

Z = sc.PROB
ROOT = Path(__file__).resolve().parent


def setup(seed, fixed=False):
    global doc, rows, size, S, extras, ks, ini, types, base, grammar, internal
    global revised, plates, types_allowed, refinement, couplings, grouped, bound
    doc = sc.inputs()
    revised = seed.get('quartets', 0)
    plates = seed.get('atoms')
    refinement = seed.get("refinement")
    if revised not in (0,2):
        raise ValueError('unknown product tables')
    prepared = sc.prepare(doc, True)
    g = grammar = prepared[3]
    internal = seed.get("closed", [])
    edits = json.loads((ROOT / "slots.json").read_bytes())
    old = json.loads((ROOT / "labels-plan.json").read_bytes())
    base = (seed if revised else old)["numerator"] / 1e30
    rows = sc.Rows(doc, prepared, edits, old)
    size = len(rows.classes)
    couplings = seed.get("couplings", [])
    grouped, bound = {}, set()
    if couplings and not fixed:
        raise ValueError("use --fixed-offers for a plan with paired requests")
    for h, item in enumerate(couplings):
        v, w = item["slots"]
        i, j, *b = item["query"]
        for r in item["rows"]:
            assert r not in grouped
            marks = {s: (k,a) for s,k,a in rows.right[r][2]}
            assert marks[v][0] == b[i]
            if w in marks:
                assert marks[v][1] and marks[w][0] == b[j]
                case = 1 + marks[w][1]
            else:
                assert not marks[v][1]
                case = 0
            grouped[r] = (h, case)
            bound.update(size + c for c in rows.code[r])
    for i in bound:
        assert all(r in grouped for r,j in rows.classes[i - size])
    S = rows.labels
    if plates is not None:
        from bilateral import joint_frames
        new = joint_frames(doc, seed)
        if refinement is not None:
            from leafdag import refined
            new = refined(seed, new)
        if not all(rows.frames[k][0] <= new[k][0] for k in new):
            raise ValueError("missing input comparisons")
        rows.frames = new
    extras = seed["private"]
    types_allowed = [True]*18 + [orientation(w) == 1 for w in extras]
    ks = rows.width * 2
    ini = []
    types = []
    # On the left the old supply order determines the kind of mark.
    # Each formerly inactive mark is now free to make requests.
    for group in rows.classes:
        found = set()
        for i, j in group:
            v, _, tags = rows.left[i]
            f, _, ts = rows.right[i]
            s, k, a = ts[j]
            if ts[j] in tags:
                d = tags.index(ts[j])
                found.add((-1, old["left"][i][d], d))
            else:
                options = [k] if k == 1 else [k, k + 9]
                (d,) = [
                    c
                    for c in options
                    if times(g.value[f[s]], rows.singleton[c,][a,]) == g.value[v[s]]
                ]
                found.add((0, d, 2))
        ((j, d, h),) = found
        ini.append([[Z, j, d]])
        types.append(h)
    ini += rows.start
    if fixed:
        for i, policy in enumerate(initial(seed)["menu"][:size]):
            types[i] = 0 if policy[0][1] < 0 else 2
    local.cache_clear()
    basepoly.cache_clear()


def initial(seed):
    menu = []
    for layer in ("left", "tags"):
        for group in rows.classes:
            (k,) = {seed[layer][i][j] for i, j in group}
            menu.append(seed["policies"][k])
    return dict(
        menu=menu,
        x=[t / 1e30 for t in seed["x"]],
        u=[t / 1e30 for t in seed["u"]],
        tilt=[0.0] * 18,
    )


def methods(a):
    number = {}
    ids = []
    options = []
    for z in a:
        key = tuple(map(tuple, z))
        if key not in number:
            number[key] = len(options)
            options.append(z)
        ids.append(number[key])
    return options, ids


@cache
def local(t):
    """Evaluate each private entry once at the trial threshold."""
    out = []
    aux = doc["auxiliary"]
    table = {
        x: sum(len(doc["factors"][i]) for i in idx) / t**5 for x, idx in aux["atoms"].items()
    }
    if plates is not None:
        table = {x: len(v) / t**5 for x, v in plates.items()}
    mirrored = {x: table[y] for x, y in aux["flip"].items()}

    def read(it):
        u = next(it)
        if u == "a":
            return table
        if u == "b":
            return mirrored
        assert u == "("
        l, r = read(it), read(it)
        end = next(it)
        assert end == ")"
        first = {**l, "*": 1.0}
        return {x: math.fsum(first[a] * r[b] for a, b in seq) for x, seq in aux["binary"].items()}

    for spec in extras:
        it = iter(spec)
        out.append(read(it))
        assert next(it, None) is None
    return np.array([[vals[s] for s in S] for vals in out])


def orientation(expr):
    """Track the extra comparisons FH and FV at the root of a private tree."""
    stack = []
    for c in expr:
        if c in "ab":
            stack.append(1 if c == "a" else -1)
        elif c == ")":
            r, l = stack.pop(), stack.pop()
            stack.append(l if l == -r else 0)
        elif c != "(":
            raise ValueError("private tree")
    only, = stack
    return only


def rowset(n, private_end):
    if n != 4 or not revised:
        return rows.words[n]
    result = set(rows.words[4])
    result.remove("VVNV")
    result.add("HVFV")
    if private_end:
        result.difference_update(["HADH", "VADB"])
        result.add("VAD*")
    else:
        result.difference_update(["NVNA", "ZVVV"])
        result.update(["NVFA", "NVHV"])
    return sorted(result)


def classify(w):
    return tuple(c if c > 18 or len(w) == 1 else sc.phys(c) for c in w)


def profiles(rows, t, menu):
    choice = {classify(a[2:]) for rul in menu for a in rul}
    fc = sc.function(rows, t)
    extra = local(t)
    w = np.concatenate([fc, np.stack([extra, np.zeros_like(extra)])], axis=1)
    table = {}
    for cols in choice:
        if len(cols) == 1:
            table[cols] = {r: sc.lookup(p, t) for r, p in rows.singleton[cols].items()}
            continue
        mat = np.zeros((2,) * len(cols))
        if revised and len(cols) == 4 and not types_allowed[cols[2]-1]:
            raise ValueError("missing FH test at third position")
        for word in rowset(len(cols), cols[-1] > 18):
            cur = 1.0
            for c, z in zip(cols, word, strict=True):
                term = [1.0, 0.0] if z == "*" else w[:, (c-1 if c <= 9 else c-10), rows.ind[z]]
                cur = np.multiply.outer(cur, term)
            mat += cur
        table[cols] = {r: mat[r] for r in product((0, 1), repeat=len(cols)) if mat[r] > 0}
    return table


@cache
def basepoly(t):
    if not internal:
        return np.tile([sc.lookup(p, t) for p in rows.rightpoly], (2, 1))
    # Replace the ordinary terminals inside the middle slot, preserving
    # the independent policies at the marked positions.
    books = profiles(rows, t, [[[Z, *rule] for rule in internal]])
    price = {}
    for width, (j, *w) in enumerate(internal, 2):
        assert w[j] == width and all(c > 18 or i == j for i, c in enumerate(w))
        for roles, value in books[classify(w)].items():
            price[width, roles[j]] = value
    weights = []
    for i, (op, *args) in enumerate(grammar.ops):
        if op == "x":
            a, b = args
            q = weights[a] * weights[b]
        elif op == "+":
            q = math.fsum(weights[d] for d in args)
        elif op in ("P", "Q") and args[0] in (2, 3):
            q = price[args[0], int(op == "Q")]
        else:
            q = sc.lookup(grammar.value[i], t)
        weights.append(q)
    values = [math.prod(weights[q] for q in row) for row, _, _ in rows.right]
    return np.tile(values, (2, 1))


class Candidates:
    """Price every partner tuple. A supporting-line test shortens each list."""

    def __init__(self, t, X):
        self.f = sc.function(rows, t).transpose(1, 0, 2)
        vals = np.vstack(
            (np.einsum("ijk,ij->ik", np.vstack((self.f, self.f)), X.reshape(18, 2)), local(t))
        )
        self.m = len(vals)
        slots = []
        count = 0
        for n in sorted(rows.words):
            idx = np.indices((self.m,) * (n - 1))
            lens = (idx < 18).sum(axis=0).ravel().astype(np.int8)
            for j in range(n):
                top = np.zeros((len(S),) + (self.m,) * (n - 1))
                partition = revised and n == 4 and j != 3
                for private_end in ([False, True] if partition else [False]):
                    for labels in rowset(n, private_end):
                        rest = [np.ones(self.m) if z == "*" else vals[:, rows.ind[z]]
                                for l, z in enumerate(labels) if l != j]
                        if partition:
                            rest[-1] = rest[-1] * ((np.arange(self.m) >= 18) == private_end)
                        part = rest[0]
                        for r in rest[1:]:
                            part = np.multiply.outer(part, r)
                        top[rows.ind[labels[j]]] += part
                if revised and n == 4 and j != 2:
                    # Axis zero holds the labels of the distinguished entry.
                    loc = [slice(None)] * n
                    loc[3-int(j < 2)] = ~np.array(types_allowed, dtype=bool)
                    top[tuple(loc)] = 0
                slots.append((j, n, count, count + len(lens), lens, top.reshape(len(S), -1)))
                count += len(lens)
        self.slots = slots
        self.sizes = np.concatenate([s[4] for s in slots])
        self.kernel = np.concatenate([s[5] for s in slots], axis=1)
        self.groups = [np.flatnonzero(self.sizes == i) for i in range(4)]
        self.t = t

    def note(self, idx, k):
        for j, n, a, b, *_ in self.slots:
            if idx < b:
                i = idx - a
                z = []
                for _ in range(n - 1):
                    i, r = divmod(i, self.m)
                    z.append(int(r) + 1)
                z.reverse()
                z.insert(j, k)
                return (j, *z)
        raise IndexError(idx)

    def index(self, act):
        j, *w = act
        for i, n, a, b, *_ in self.slots:
            if i == j and n == len(w):
                v = 0
                for p, c in enumerate(w):
                    if p != j:
                        v = self.m * v + c - 1
                return a + v
        raise IndexError(act)

    def available(self, k, costs, known, quota=12):
        # At each end of an interval in slope retain all candidates
        # that could improve on any of 'quota' common witnesses.
        score = self.f[k - 1] @ self.kernel
        active = {self.index(z[1:]) for pol in known for z in pol if z[1] >= 0 and len(z) > 3}
        slopes = np.unique(costs[:, 1] / np.where(costs.sum(axis=1) > 0, costs.sum(axis=1), 1))
        for ix in self.groups:
            if not len(ix):
                continue
            subset = score[:, ix]

            def trim(col, q, arr):
                if len(arr) <= quota or len(q) < 1:
                    return arr
                mid = len(q) // 2
                vals = col[0] + q[mid] * (col[1] - col[0])
                pick = np.argpartition(-vals, quota - 1)[:quota]
                if len(q) == 1:
                    return arr[pick]
                passable = np.zeros(len(arr), dtype=bool)
                for v in (q[0], q[-1]):
                    y = col[0] + v * (col[1] - col[0])
                    passable |= y >= min(y[pick]) - 1e-15
                new = arr[passable]
                if len(new) <= quota * 4:
                    return new
                h = col[:, passable]
                return np.r_[trim(h, q[:mid], new), trim(h, q[mid:], new)]

            active.update(map(int, trim(subset, slopes, ix)))
        codes = []
        values = []
        multiplicity = []
        for v in (-k, k, k + 9):
            if v == 10:
                continue
            entries = rows.singleton[v,]
            codes.append((0, v))
            values.append([sc.lookup(entries.get((j,), {}), self.t) for j in (0, 1)])
            multiplicity.append([0] * 18)
        for idx in sorted(active):
            act = self.note(idx, k)
            j, *w = act
            count = [0] * 18
            for p, v in enumerate(w):
                if p != j and v <= 18:
                    count[v - 1] += 1
            codes.append(act)
            values.append(score[:, idx])
            multiplicity.append(count)
        return codes, np.array(values), np.array(multiplicity, float)


class Mixed:
    """Differentiate the sum in both price vectors, preserving multiplicities."""

    def __init__(self, t, menu):
        self.t = t
        self.rows = rows
        self.menu = menu
        opt, ids = methods(menu)
        self.ids = ids
        self.opt = opt
        self.p = basepoly(t)
        books = profiles(rows, t, [[a for a in rules if a[1] >= 0] for rules in opt])

        paired = profiles(rows, t, [[[Z, *a["query"][1:]]] for a in couplings]) if couplings else {}
        start = 2 * len(opt)
        self.start = start

        def layer():
            for c, ch in enumerate(opt):
                for prob, j, *w in ch:
                    if j < 0:
                        for a in range(2):
                            yield 2 * c + a, prob / Z, [36 + 2 * w[0] - 2 + a]
                    else:
                        for roles, v in books[classify(w)].items():
                            yield (
                                2 * c + roles[j],
                                prob / Z * v,
                                [
                                    2 * w[l] - 2 + a
                                    for l, a in enumerate(roles)
                                    if j != l and w[l] <= 18
                                ],
                            )

            for h, item in enumerate(couplings):
                i, j, *b = item["query"]
                for tags, weight in paired[classify(b)].items():
                    entry = 1 + tags[j] if tags[i] else 0
                    rest = [2*w - 2 + tags[l] for l,w in enumerate(b)
                            if l not in (i,j) and w <= 18]
                    yield start + 3*h + entry, weight, rest

        def block():
            binned = defaultdict(float)
            for ix, (_, b, tags) in enumerate(rows.right):
                for side in (0, 1):
                    key = (
                        rows.layout[b] if not side else b + 5,
                        tuple(
                            2 * ids[rows.code[ix][j] + side * size] + a
                            for j, (_, k, a) in enumerate(tags)
                        ),
                    )
                    if side and ix in grouped:
                        h, a = grouped[ix]
                        key = (b + 5, (start + 3*h + a,))
                    binned[key] += self.p[side, ix]
            for (b, I), v in binned.items():
                yield b, v, I

        n = start + 3 * len(couplings)
        self.acts = sc.Monomials(72, n, layer())
        self.blks = sc.Monomials(n, 10, block())

    def data(self, x, u):
        v, J = self.acts.pair(np.r_[x, u])
        w, K = self.blks.pair(v)
        l, r = w[:5], w[5:]
        score = l @ r
        product = (np.r_[r, l] @ K / np.where(v > 0, v, 1)) @ J / score
        return score, product[36:], product[:36], v, l, r

    def solve(self, x, u):
        def eq(z):
            X, U = np.exp(z).reshape(2, -1)
            s, b, d, *_ = self.data(X, U)
            a = b[::2] + b[1::2]
            return np.r_[np.log(d / b), np.log(X * U * a.repeat(2) / b)]

        h = root(eq, np.log(np.r_[x, u]), tol=1e-11)
        err = np.max(abs(h.fun))
        if not err < 1e-8:
            raise ValueError((err, h.message))
        X, U = np.exp(h.x).reshape(2, -1)
        return X, U, self.data(X, U)[0]

    def shadow(self, x, u):
        score, b, d, v, l, r = self.data(x, u)
        A = np.zeros((2 * size, 2))
        for i, (_, block, tags) in enumerate(rows.right):
            for j, (_, k, a) in enumerate(tags):
                for f in range(2):
                    if f and i in grouped:
                        continue
                    use = (l[block] if f else r[rows.layout[block]]) * self.p[f, i] / score
                    if len(tags) > 1:
                        c = self.ids[rows.code[i][1 - j] + f * size]
                        use *= v[2 * c + tags[1 - j][2]]
                    A[rows.code[i][j] + f * size, a] += use
        return A, b, d

    def committed(self, x, u):
        if not couplings:
            return np.zeros(18)
        v, J = self.acts.pair(np.r_[x, u])
        w, K = self.blks.pair(v)
        l, r = w[:5], w[5:]
        target = (np.r_[r,l] @ K / np.where(v>0, v, 1))[self.start:]
        orders = target @ J[self.start:, :36] / (l @ r)
        return orders.reshape(18,2).sum(axis=1)


def select(model, x, u, keep=12, eligible=None):
    costs, b, d = model.shadow(x, u)
    budget = b[::2] + b[1::2]
    active = []
    profit = []
    usage = []
    prices = []
    dual = Counter()
    bank = Candidates(model.t, x)
    for k in range(1, 10):
        scope = [i for i, t in enumerate(ks) if t == k]
        opts, scores, shape = bank.available(
            k, costs[scope], [model.menu[i] for i in scope], keep
        )
        shape = shape[:, :18]
        opts.extend([(-1, k), (-1, k + 9)])
        scores = np.vstack((scores, u[2 * k - 2 : 2 * k], u[2 * k + 16 : 2 * k + 18]))
        shape = np.vstack((shape, -np.eye(18)[[k - 1, k + 8]]))
        lookup = {o: i for i, o in enumerate(opts)}
        pmax = len(opts) - 2
        multiplicities = shape[:pmax].sum(axis=1)
        for c, w in enumerate(ks):
            if k != w:
                continue
            known = model.menu[c]
            if c in bound:
                assert not np.any(costs[c])
                active.append((c, (0,k)))
                profit.append(0)
                prices.append(0)
                usage.append(np.zeros(18))
                continue
            old_supply = c < size and types[c] < 2
            may_offer = old_supply if eligible is None else c in eligible
            allowed = set()
            if may_offer:
                allowed.update([pmax, pmax + 1])
            assert not any(p[1] < 0 for p in known) or may_offer
            val = scores @ costs[c]
            old = math.fsum(val[lookup[tuple(seq[1:])]] * (seq[0] / Z) for seq in known)
            for rec in known:
                allowed.add(lookup[tuple(rec[1:])])
            if not old_supply or eligible is not None:
                q = val[:pmax]
                allowed.update(np.argpartition(-q, keep)[:keep])
                allowed.update(range(2 + int(k > 1)))
                for tilt in (-0.003, 0.003):
                    t = q * (1 + tilt * multiplicities)
                    allowed.update(np.argpartition(-t, 3)[:3])
            dual[types[c] if c < size else 3] += max(val[code] for code in allowed) - old
            for code in sorted(allowed):
                active.append((c, opts[code]))
                profit.append(val[code] - old)
                prices.append(val[code])
                usage.append(shape[code])
    n = 2 * size
    A = csc_matrix(
        (np.ones(len(active)), ([c for c, h in active], range(len(active)))),
        shape=(n, len(active)),
    )
    D = np.array(usage).T * np.array(prices) * 1000
    lower = np.minimum(D, 0)
    with warnings.catch_warnings():
        warnings.filterwarnings(
            "ignore", category=OptimizeWarning, message="Unrecognized options.*"
        )
        opt = linprog(
            -np.array(profit) * 1e10,
            A_eq=vstack([A, D], format="csc"),
            b_eq=np.r_[np.ones(n), -1000 * model.committed(x, u)],
            A_ub=csc_matrix(lower),
            b_ub=-200 * budget,
            method="highs",
            options={
                "threads": 1,
                "primal_feasibility_tolerance": 1e-9,
                "dual_feasibility_tolerance": 1e-8,
            },
        )
    if not opt.success:
        raise ArithmeticError(opt.message)
    chosen = [[] for _ in range(n)]
    for p, (c, act) in zip(opt.x, active):
        if p > 1e-10:
            chosen[c].append([round(float(p) * 1e15) * 10**27, *act])
    for c in bound:
        chosen[c] = [line[:] for line in model.menu[c]]
    for row in chosen:
        largest = max(row)
        largest[0] += Z - sum(r[0] for r in row)
        assert min(p[0] for p in row) > 0
        row.sort()
    print(
        "predicted",
        -opt.fun / 1e10,
        "vars",
        len(active),
        "dual",
        [round(float(dual[j]) * 1e7, 4) for j in range(4)],
        "binding",
        np.sum(opt.ineqlin.residual < 1e-10),
        "supply",
        sum(any(a[1] < 0 for a in ch) for ch in chosen),
        flush=True,
    )
    return chosen, opt.eqlin.marginals[-18:] * 1e-7


def proposal(raw, order=None):
    X, U = map(np.array, (raw["x"], raw["u"]))
    menu = raw["menu"]
    t = base
    # The slope only sets the numerical step. Threshold validity is
    # determined separately by exact verification.
    for _ in range(7):
        X, U, score = Mixed(t, menu).solve(X, U)
        t += (score - 1) / 89
    num = math.floor(t * 1e12) - 3
    X, U, score = Mixed(num / 1e12, menu).solve(X, U)
    used, ids = methods(menu)
    assert len(used) + len(couplings) <= 192
    entries = [[[ids[c + i * size] for c in cs] for cs in rows.code] for i in (0, 1)]
    if order is None:
        assert all(
            all((j < 0) == (i < size and types[i] < 2) for p, j, *b in z)
            for i, z in enumerate(menu)
        )
    print("trial", num / 1e12, "numerical margin", score - 1, flush=True)
    trial = dict(
        numerator=num * 10**18,
        x=[round(float(q) * 1e15) * 10**15 for q in X],
        u=[round(float(q) * 1e15) * 10**15 for q in U],
        policies=used,
        left=entries[0],
        tags=entries[1],
        private=extras,
    )
    if order is not None:
        trial["order"] = order
    if internal:
        trial["closed"] = internal
    if revised:
        trial["quartets"] = revised
    if plates is not None:
        trial["atoms"] = plates
    if refinement is not None:
        trial["refinement"] = refinement
    if couplings:
        trial["couplings"] = couplings
    return trial


def advance(raw, keep, eligible=None, relaxation=1.0):
    X, U, tilt = map(np.array, (raw["x"], raw["u"], raw["tilt"]))
    menu = raw["menu"]
    model = Mixed(base, menu)
    if "score" not in raw and not couplings:
        X, U, _ = model.solve(X, U)
    X = X * np.exp(tilt.repeat(2))
    U = U / np.exp(tilt.repeat(2))
    for _ in range(4):
        _, b, *_ = model.data(X, U)
        X = b / ((b[::2] + b[1::2]).repeat(2) * U)
    new, move = select(model, X, U, keep, eligible)
    updated = Mixed(base, new)
    V, W, score = updated.solve(X, U)
    tilt = relaxation * (move + np.log(X / V)[::2])
    supply = updated.data(V, W)[1]
    print(
        "score",
        score,
        "tilt",
        np.max(abs(tilt)),
        "minimum supply",
        min(supply),
        "policies",
        len(updated.opt),
        flush=True,
    )
    return dict(x=V.tolist(), u=W.tolist(), tilt=tilt.tolist(), score=score, menu=new)


def permitted_supplies():
    """A sufficient ordering rule for two positions.

    A class can follow another when every occurrence of the later class
    sees the same earlier class with the same role. Otherwise the pair
    of classes is forbidden here. Physical comparisons in the verifier
    still test every witness from scratch.
    """
    needs = []
    neighbors = []
    for members in rows.classes:
        seen = set()
        for i, j in members:
            tags = rows.right[i][2]
            seen.add(None if len(tags) == 1 else (rows.code[i][1 - j], tags[1 - j][2]))
        needs.append(next(iter(seen))[0] if len(seen) == 1 and None not in seen else None)
        neighbors.append({p[0] for p in seen if p is not None})
    bad = [
        {j for j in others if needs[i] != j and needs[j] != i}
        for i, others in enumerate(neighbors)
    ]
    old = {i for i, state in enumerate(types) if state < 2}
    chosen = old | {i for i, others in enumerate(bad) if not others}
    assert all(chosen.isdisjoint(bad[i]) for i in chosen)
    print("eligible classes", len(chosen), "of", size, flush=True)
    return chosen, needs


def supply_order(state, eligible, needs):
    offers = set()
    for i, policy in enumerate(state["menu"]):
        kinds = {j < 0 for n, j, *w in policy}
        if len(kinds) != 1:
            return None
        if True in kinds:
            assert i in eligible
            offers.add(i)
    result = []
    for i, tags in enumerate(rows.code):
        chosen = [j for j, c in enumerate(tags) if c in offers]
        if len(chosen) == 2:
            if needs[tags[0]] == tags[1]:
                chosen.reverse()
            else:
                assert needs[tags[1]] == tags[0]
        result.append([rows.right[i][2][j][0] for j in chosen])
    return result


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--seed", type=Path, default=ROOT / "both-plan.json")
    parser.add_argument("--rounds", type=int, default=3, help="total completed rounds desired")
    parser.add_argument("--keep", type=int, default=12, help="shortlist length per class")
    parser.add_argument(
        "--emit", action="store_true", help="write a trial certificate for the best score"
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reorder", action="store_true", help="vary which marks supply places")
    mode.add_argument("--fixed-offers", action="store_true", help="preserve the supply lists")
    parser.add_argument("--library", type=Path, help="plan extending the seed's private tables")
    parser.add_argument("--closed", type=Path, help="plan also giving the internal instructions")
    parser.add_argument("--relax", type=float, default=1.0, help="scale the price correction")
    opt = parser.parse_args()
    if not __debug__ or opt.rounds < 1 or not 4 <= opt.keep <= 100:
        raise ValueError("options")
    if not 0 < opt.relax <= 1:
        raise ValueError("price correction")
    dest = opt.directory
    dest.mkdir(parents=True, exist_ok=True)
    files = [
        opt.seed,
        ROOT / "slots.json",
        ROOT / "labels-plan.json",
        ROOT / "search.py",
        ROOT / "bilateral.py",
        ROOT / "leafdag.py",
        ROOT.parent / "marks" / "raw.py",
        ROOT.parent / "marks" / "ingredients.json.gz",
        Path(__file__),
    ]
    for source in (opt.library, opt.closed):
        if source is not None:
            files.append(source)
    stamp = dict(
        keep=opt.keep,
        reorder=opt.reorder,
        fixed=opt.fixed_offers,
        relax=opt.relax,
        library=opt.library is not None,
        internal=opt.closed is not None,
        hashes=[sha256(f.read_bytes()).hexdigest() for f in files],
    )
    spec = dest / "inputs.json"
    if spec.exists():
        if json.loads(spec.read_bytes()) != stamp:
            raise ValueError("incompatible checkpoints")
    else:
        sc.save(spec, stamp)
    seed = json.loads(opt.seed.read_bytes())
    for source in (opt.library, opt.closed):
        if source is not None:
            data = json.loads(source.read_bytes())
            old = seed["private"]
            assert data["private"][:len(old)] == old
            seed["private"] = data["private"]
    if opt.closed is not None:
        seed["closed"] = data["closed"]
    vary = (opt.reorder or "order" in seed or "closed" in seed) and not opt.fixed_offers
    eligible = needs = None
    saved = None
    best = None
    initialized = False

    def prepare():
        setup(seed, opt.fixed_offers)
        return permitted_supplies() if vary else (None, None)

    for i in range(opt.rounds):
        target = dest / ("round-%04d.json" % i)
        if target.exists():
            saved = json.loads(target.read_bytes())
            print("resume", i, saved["score"], flush=True)
        else:
            if not initialized:
                eligible, needs = prepare()
                initialized = True
            state = initial(seed) if saved is None else saved
            saved = advance(state, opt.keep, eligible, opt.relax)
            sc.save(target, saved)
        if vary and any(len({p[1] < 0 for p in choices}) > 1 for choices in saved["menu"]):
            print("skip mixed supply and request policy", i, flush=True)
            continue
        if best is None or saved["score"] > best[0]:
            best = (saved["score"], i, saved)
    if best is None:
        raise ArithmeticError("no round with separate supply and request policies")
    print("best at round", best[1], best[0], flush=True)
    if opt.emit:
        trial = dest / ("trial-%04d.json" % best[1])
        if not trial.exists():
            if not initialized:
                eligible, needs = prepare()
            order = supply_order(best[2], eligible, needs) if vary else seed.get("order")
            sc.save(trial, proposal(best[2], order))
        print("trial plan", trial, flush=True)


if __name__ == "__main__":
    run()
