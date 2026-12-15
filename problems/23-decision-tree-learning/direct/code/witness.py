"""Construct and independently validate local contradictions, on small inputs."""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from erasure import combine, spanning_subset
from local_tests import Test


def equality_graph(instance, selection, limit, word_cap):
    """Each edge is supported by one block. Empty lists force equality vacuously."""
    masks = instance.masks(selection)
    adj = [dict() for _ in instance.generator]
    for b, (points, mask) in enumerate(zip(instance.blocks, masks)):
        if sum(a.bit_count() for a in mask) > limit:
            continue
        words = instance.accepted_words(mask)
        if len(words) > word_cap:
            raise ValueError("local list bound failed")
        cols = [tuple((w >> i) & 1 for w in words) for i in range(instance.width)]
        for i, u in enumerate(points):
            for j in range(i):
                v = points[j]
                if cols[i] == cols[j] and u != v:
                    adj[u][v] = adj[v][u] = b
    return adj


def carve(adj, rho):
    """Return balls, paths of witness blocks, and the discarded boundary."""
    if not 0 < rho <= 1:
        raise ValueError("rho must be in (0,1]")
    remaining, discard, cores = set(range(len(adj))), set(), []
    while remaining:
        center = min(remaining)
        paths, front = {center: ()}, {center}
        while True:
            layer = {}
            for i in sorted(front):
                for j, b in sorted(adj[i].items()):
                    if j in remaining and j not in paths:
                        layer.setdefault(j, paths[i] + (b,))
            if len(layer) <= rho * len(paths):
                break
            paths.update(layer)
            front = layer.keys()
        discard.update(layer)
        remaining.difference_update(layer)
        remaining.difference_update(paths)
        cores.append((center, paths))
    return tuple(cores), frozenset(discard)


def violation_polynomial(clause, forms):
    """Multilinear GF(2) coefficients as a set of square-free monomials."""
    p = {0}
    for lit in clause:
        # A positive literal fails at zero. A negative one fails at one.
        ids = forms[abs(lit)-1]
        factor = {1 << i for i in range(ids.bit_length()) if ids >> i & 1}
        if lit > 0:
            factor.add(0)
        out = set()
        for monomial, term in product(p, factor):
            out.symmetric_difference_update({monomial | term})
        p = out
    return p


def basis_clauses(clauses, forms):
    """Retain independent input clauses, never a synthetic linear combination."""
    pivots, basis = {}, []
    for c, clause in enumerate(clauses):
        row = violation_polynomial(clause, forms)
        while row:
            i = max(row)
            if i not in pivots:
                pivots[i] = row
                basis.append(c)
                break
            row ^= pivots[i]
    return tuple(basis)


@dataclass(frozen=True)
class Witness:
    test: Test
    centers: tuple
    repairs: tuple
    forms: tuple
    erased: tuple
    core_sizes: tuple


def witness(instance, selection, limit, word_cap, max_small,
            rho=Fraction(1, 256), repair=None):
    """Attempt the proof construction. A failed precondition raises ValueError.

    If no geometric repair routine is supplied, binary elimination produces
    a possibly longer recovery. The caller can check the locality explicitly.
    """
    selection = frozenset(selection)
    masks = instance.masks(selection)
    adj = equality_graph(instance, selection, limit, word_cap)
    cores, _ = carve(adj, rho)
    paths, centers, representative = {}, [], {}
    for center, support in cores:
        if len(support) <= max_small:
            continue
        paths.update(support)
        representative.update({i: len(centers) for i in support})
        centers.append(center)
    erased = tuple(sorted(set(range(len(adj))) - paths.keys()))
    live = tuple(sorted(paths))
    repairs, forms = [], []
    for i in range(instance.variables):
        support = (repair(instance.generator, erased, i) if repair else
                   spanning_subset(instance.generator, live, 1 << i))
        if (support is None or not set(support) <= paths.keys()
                or combine(instance.generator, support) != 1 << i):
            raise ValueError("missing or incorrect erasure repair")
        value = 0
        for j in support:
            value ^= 1 << representative[j]
        repairs.append(tuple(support))
        forms.append(value)
    clauses = basis_clauses(instance.clauses, forms)
    variables = {abs(lit)-1 for c in clauses for lit in instance.clauses[c]}
    blocks = sorted({b for i in variables for u in repairs[i] for b in paths[u]})
    test = Test(tuple((b, masks[b]) for b in blocks), clauses)
    return Witness(test, tuple(centers), tuple(repairs), tuple(forms), erased,
                   tuple(len(p) for _, p in cores))


def check(instance, selection, test, cap):
    """Verify by input equations and masks only. No graph, path, or basis is trusted."""
    if len(test.blocks) > cap or len(test.clauses) > cap:
        return False
    bs = [b for b, _ in test.blocks]
    if (len(set(bs)) != len(bs) or len(set(test.clauses)) != len(test.clauses)
            or any(b not in range(len(instance.blocks)) for b in bs)
            or any(c not in range(len(instance.clauses)) for c in test.clauses)):
        return False
    if any(len(masks) != instance.length or any(m < 0 or m >> instance.alphabet
                                                for m in masks)
           for _, masks in test.blocks):
        return False
    return (set(selection).isdisjoint(instance.members(test))
            and not instance.locally_possible(test))
