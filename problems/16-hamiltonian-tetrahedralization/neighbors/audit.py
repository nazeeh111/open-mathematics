"""Uncompressed test of all virtual requests, including repeated ** pairs.

The input cell choices come from routes.cases. This checks the path
computation by a different method: permutations and cuts on each virtual
disk, followed by disjoint unions of vertex sets of paths in candidate
graphs. Neither end of an abstract visit has to be specified.
"""

import re
from functools import cache
from itertools import pairwise, permutations, product
from pathlib import Path

from routes import HEX, RIM, cases, check, maximal

ROOT = Path(__file__).resolve().parent


def key(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))


@cache
def owners(mesh, n):
    result = {}
    for j in range(n):
        face = {"8", str(j), str((j+1) % n)}
        (result[str(j)],) = [t for t in mesh if face.issubset(t)]
    return result


@cache
def all_keys(mesh, n):
    assigned = owners(mesh, n)
    ports = {t: ["*", *(i for i in assigned if assigned[i] == t)] for t in mesh}
    found = set()
    for p in permutations(mesh):
        for split in product((0, 1), repeat=len(p)-1):
            if any(not split[i] and len(set(a) & set(b)) != 3
                   for i, (a, b) in enumerate(pairwise(p))):
                continue
            cuts = [0, *(i+1 for i, cut in enumerate(split) if cut), len(p)]
            options = [list(product(ports[p[a]], ports[p[b-1]])) for a, b in pairwise(cuts)]
            for req in product(*options):
                labels = [x for pair in req for x in pair if x != "*"]
                if len(labels) == len(set(labels)):
                    found.add(key(req))
    return found


@cache
def path_masks(mesh, n, pair):
    own = owners(mesh, n)
    a, b = pair
    edges = [[j for j, w in enumerate(mesh) if len(set(t) & set(w)) == 3] for t in mesh]
    possible = set()

    def visit(i, used):
        if b == "*" or mesh[i] == own[b]:
            possible.add(used)
            if b != "*":
                return
        for j in edges[i]:
            if not (1 << j) & used:
                visit(j, used | (1 << j))

    for i, t in enumerate(mesh):
        if a == "*" or t == own[a]:
            visit(i, 1 << i)
    return possible


@cache
def feasible(mesh, n, req):
    paths = sorted((path_masks(mesh, n, p) for p in req), key=len)
    full = (1 << len(mesh)) - 1
    possible = {0}
    for layer in paths[:-1]:
        possible = {p | q for p in possible for q in layer if not p & q}
    return any(full ^ p in paths[-1] for p in possible)


def audit_selection():
    count = repeated = 0
    for case, virtual, choices, rim in cases():
        requests = all_keys(virtual, len(rim))
        closure = set()
        for word in maximal(virtual, rim):
            pairs = word.split("/")
            assert len(set(pairs)) == len(pairs)
            for p in product(*(list(product({a, "*"}, {b, "*"})) for a, b in pairs)):
                closure.add(key(p))
        assert closure == requests
        for r in requests:
            assert any(feasible(t, len(rim), r) for t in choices), (case, r)
            repeated += int(r.count(("*", "*")) >= 2)
        count += len(requests)
    assert (count, repeated) == (11604, 2195)
    print(count, "uncompressed tests including", repeated, "with repeated free pairs")


def audit_orders():
    paper = (ROOT.parent / "neighboring-stars.tex").read_text()
    # The explicit sequences in Sections 3 and 4, in printed order.
    data = [
        ("D03", "02/35", 5),
        ("L", "15/23", 5), ("L", "05/13", 6), ("L", "35", 6), ("L", "05/1*/23", 5),
        ("R", "02", 6), ("R", "04/23", 5), ("R", "05/24", 6), ("R", "05/23/4*", 5),
        ("S", "14", 5), ("A4", "14", 5), ("S", "02/35", 6)
    ]
    pools = {case: choices for case, _, choices, _ in cases()}
    body = paper.split(r"\section{An obstruction", 1)[0]
    body = body.replace("\\mid\n", "\\mid ")
    rows = [line for line in body.splitlines() if re.match(r"\s*\d{4}(\\ |&)", line)]
    assert len(rows) == len(data)+1
    rows[:2] = [r"\mid".join(rows[:2])]
    for line, (tag, word, index) in zip(rows, data):
        walks = [re.findall(r"\d{4}", s) for s in line.split(r"\mid")]
        check(pools[tag][index], word, walks, RIM)
    assert len(HEX) == 14
    for j, v in enumerate(HEX):
        assert re.search(rf"\b{j}\s*&\s*\$"+",".join(t[:-1] for t in v)+r"\$", paper)
    print(len(data), "printed orders and 14 triangulations checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    audit_orders()
    audit_selection()
