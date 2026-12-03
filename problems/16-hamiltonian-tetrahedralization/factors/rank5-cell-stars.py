"""Sufficient simultaneous two-layer replacements of isolated weak star regions."""

import sys
from functools import lru_cache
from itertools import combinations, pairwise, product
from pathlib import Path
from runpy import run_path

g = run_path(str(Path(__file__).with_name("rank5-cell-glue.py")))


def has_path(vertices, edges):
    vs = sorted(vertices)
    index = {v: j for j, v in enumerate(vs)}
    adj = [0] * len(vs)
    for a, b in edges:
        if a == b:
            continue
        adj[index[a]] |= 1 << index[b]
        adj[index[b]] |= 1 << index[a]

    @lru_cache(None)
    def rec(t, left):
        if not left:
            return True
        opt = adj[t] & left
        while opt:
            v = (opt & -opt).bit_length() - 1
            if rec(v, left ^ (1 << v)):
                return True
            opt &= opt - 1
        return False

    return any(rec(v, ((1 << len(vs)) - 1) ^ (1 << v)) for v in range(len(vs)))


def replacements(kernel, family, selected, states):
    n = 1 + max(max(a, b) for a, b, _ in kernel)
    original = []
    private = {}
    fresh = n
    for j, (a, b, run) in enumerate(kernel):
        if run:
            private[j] = fresh
            original.extend([(j, a, fresh), (j, fresh, b)])
            fresh += 1
        else:
            original.append((j, a, b))
    owner = {}
    port = {}
    new_edges = []
    universe = set(range(fresh))
    for h, (length, twist) in zip(selected, states):
        cycle, nodes = family[h]
        members = {v for v in range(n) if nodes >> v & 1}
        members.update(v for j, v in private.items() if cycle >> j & 1)
        contacts = []
        for i, (j, a, b) in enumerate(original):
            if cycle >> j & 1:
                continue
            for k, v in enumerate((a, b)):
                if v in members:
                    contacts.append((v, i, k))
        bycell = {}
        for v, i, k in contacts:
            bycell.setdefault(v, []).append((i, k))
        assert 1 <= len(bycell) <= 2 and all(len(row) == 2 for row in bycell.values())
        for v in members:
            assert v not in owner
            owner[v] = h
        universe -= members
        layers = [
            list(range(fresh, fresh + length)),
            list(range(fresh + length, fresh + 2 * length)),
        ]
        fresh += 2 * length
        for row in layers:
            universe.update(row)
            new_edges.extend(pairwise(row))
        new_edges.extend(zip(*layers))
        for side, v in enumerate(sorted(bycell)):
            for layer, contact in enumerate(bycell[v]):
                port[contact] = layers[layer ^ (twist if side else 0)][
                    -1 if side else 0
                ]
    for i, (j, a, b) in enumerate(original):
        if (
            a in owner
            and b in owner
            and owner[a] == owner[b]
            and family[owner[a]][0] >> j & 1
        ):
            continue
        new_edges.append(
            (port[i, 0] if a in owner else a, port[i, 1] if b in owner else b)
        )
    return has_path(universe, new_edges)


def succeeds(k, fam):
    options = []
    for h, (cm, nm) in enumerate(fam):
        if any(cm & c for j, (c, n) in enumerate(fam) if j != h):
            continue
        contacts = {
            v
            for j, (c, n) in enumerate(fam)
            if j != h
            for v in range(nm.bit_length())
            if (nm & n) >> v & 1
        }
        if 1 <= len(contacts) <= 2:
            options.append((h, len(contacts)))
    for count in range(1, len(options) + 1):
        for choice in combinations(options, count):
            if any(fam[h][1] & fam[j][1] for (h, _), (j, _) in combinations(choice, 2)):
                continue
            hs = [h for h, c in choice]
            states = [
                [(1, 0)] if c == 1 else list(product(range(1, 5), (0, 1)))
                for h, c in choice
            ]
            if all(replacements(k, fam, hs, z) for z in product(*states)):
                return hs
    return None


if __name__ == "__main__":
    for i, k, fam in g["concrete_cores"](sys.argv[1]):
        print(i, succeeds(k, fam), flush=True)
