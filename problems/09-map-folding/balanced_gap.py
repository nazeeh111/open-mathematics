"""Verify zero signed sums of actual layer orders on an unfoldable grid."""

import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from asymmetric_capped import OrderCNF, run_solver
from closure import close, maekawa, problem, witness
from equality_stream import encode_word
from longitudinal_code import valid_order
from minimal_factors import restrict_columns
from strip_join import hinges


HERE = Path(__file__).resolve().parent


def signed_vector(n, labels, order):
    if sorted(order) != list(range(3*n)):
        raise ValueError("expected a permutation of all cells")
    rank = {v: i for i, v in enumerate(order)}
    edges, pairs = problem(n, labels)
    assert all(rank[a] < rank[b] for a, b, _ in edges)
    return tuple(int(rank[a] < rank[c] < rank[b] < rank[d]) -
                 int(rank[c] < rank[a] < rank[d] < rank[b]) for a, b, c, d in pairs)


def check_orders(n, labels, orders):
    assert maekawa(n, labels)
    vectors = [signed_vector(n, labels, o) for o in orders]
    assert all(any(v) for v in vectors)
    assert all(sum(t) == 0 for t in zip(*vectors, strict=True))
    return [sum(x != 0 for x in v) for v in vectors]


def append_column(n, labels, orders, bit):
    """Clone the last column and choose the direction of its top-row hinge."""
    def parent(v):
        r, c = divmod(v, n+1)
        return r*n + min(c, n-1)

    old = {(min(a, b), max(a, b)): a < b for a, b, _ in problem(n, labels)[0]}
    bits = []
    for a, b, _ in hinges(3, n+1):
        r, c = divmod(a, n+1)
        u, v = parent(a), parent(b)
        forward = (bool(bit) != (r == 1)) if u == v else old[u, v]
        bits.append(str(int(not forward) ^ ((r+c) % 2)))
    extended = []
    for order in orders:
        new = []
        for cell in order:
            r, c = divmod(cell, n)
            v = r*(n+1) + c
            if c != n-1:
                new.append(v)
            elif bool(bit) != (r == 1):
                new.extend((v, v+1))
            else:
                new.extend((v+1, v))
        extended.append(new)
    return n+1, ''.join(bits), extended


def exclusion(n, labels, solver, checker, directory):
    clauses = OrderCNF(n, problem(n, labels)[0])
    cnf, proof = directory/f"gap-{n}.cnf", directory/f"gap-{n}.lrat"
    clauses.write(cnf, [])
    run_solver(solver, cnf, 20, proof)
    subprocess.run([checker, str(cnf), str(proof)], check=True)


def check(solver=None, checker=None):
    data = json.loads((HERE/"balanced_gap.json").read_text())
    n, labels = encode_word(data["word"])
    assert n == 14 and labels == data["labels"]
    rungs = {min(a,b): (a,b) for a,b,p in problem(n, labels)[0] if p == 3}
    def pad(order):
        return [v for cell in order for v in rungs.get(cell, (cell,))]
    all_orders = [pad(o) for o in data["pair"] + data["triple"]]
    for group in (all_orders[:2], all_orders[2:]):
        print(f"Width 14, {len(group)} orders, crossings {check_orders(n,labels,group)}.")
    width, shorter = restrict_columns(n, labels, 1, n)
    orders = [[(v//n)*width + v%n-1 for v in reversed(order) if v%n] for order in all_orders]
    for group in (orders[:2], orders[2:]):
        check_orders(width, shorter, group)
    for start in (0, 1):
        size, sub = restrict_columns(width, shorter, start, start+width-1)
        edges, pairs = problem(size, sub)
        order = witness(size, edges, pairs, close(size, edges, pairs))
        assert order is not None and valid_order(order, edges)
    print("Width 13 retains both signed cancellations; both end deletions fold.")
    for bit in (0, 1):
        size, word, extended = append_column(width, shorter, orders, bit)
        check_orders(size, word, extended[:2])
        check_orders(size, word, extended[2:])
    if solver:
        scratch = HERE/"lean/.build"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as directory:
            for k, word in ((n, labels), (width, shorter)):
                exclusion(k, word, solver, checker, Path(directory))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver")
    parser.add_argument("--lrat-checker")
    args = parser.parse_args()
    if not __debug__ or bool(args.solver) != bool(args.lrat_checker):
        parser.error("enable assertions and provide either both proof tools or neither")
    check(args.solver, args.lrat_checker)
