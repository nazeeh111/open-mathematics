"""Check the projected ending formula on reference sorters and on depths one lower."""
import argparse
from hashlib import sha256
import io
import json
import lzma
from pathlib import Path
import sys

from compact import build, require

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent
sys.path.insert(0, str(BASE))
from check import check, read_network
from lrat import verify

TARGETS = [(5, 4), (6, 4), (7, 5), (8, 5), (9, 6), (10, 6)]


def timed(n, depth):
    """Put the first row in adjacent order and orient every later gate."""
    source = read_network(BASE/"networks"/f"{n}.txt", n, depth)
    order = [i for edge in source[0] for i in edge]
    order += sorted(set(range(n))-set(order))
    position = [order.index(i) for i in range(n)]
    rows = []
    for layer in source:
        row = []
        for i, j in layer:
            position[i], position[j] = sorted((position[i], position[j]))
            row.append((position[i], position[j]))
        rows.append(row)
    require(position == list(range(n)), "unexpected output permutation")
    require(rows[0] == [(i, i+1) for i in range(0, n-1, 2)], "first row")
    check(n, rows)
    return rows


def act(word, layer):
    for i, j in layer:
        if word & (1 << i) and not word & (1 << j):
            word ^= (1 << i) | (1 << j)
    return word


def positive(n, depth):
    """Give every variable a concrete value, using the full nontrivial first image."""
    rows = timed(n, depth)
    full = (1 << n)-1
    words = [x for x in range(1 << n) if x == act(x, rows[0]) and
             x != (1 << n) - (1 << (n-x.bit_count()))]
    cnf = build(n, depth, words)
    model = {1}
    for t, gates in enumerate(cnf.layers):
        mates = list(range(n))
        for i, j in rows[t+1]:
            mates[i], mates[j] = j, i
        model.update(gates[i, j] for i, j in enumerate(mates))
    final = {j for i, j in rows[-1] if i+1 == j}
    model.update(cnf.final[j] for j in final)
    model.update(cnf.role[i] for i, _ in rows[-2])
    highest = max(g for row in cnf.layers for g in row.values())
    chosen = {}
    for word in words:
        left = (word & -word).bit_length()-1
        right = (word ^ full).bit_length()
        x = word
        for row in rows[1:-2]:
            x = act(x, row)
            for p in range(left, right):
                highest += 1
                if x & (1 << p):
                    model.add(highest)
        k = n-x.bit_count()
        if k not in final:
            for i, j in rows[-2]:
                if x & (1 << i) and not x & (1 << j):
                    require(k-2 <= i < k <= j <= k+1, "unexpected active pair")
                    bit = (k-1-i) ^ (j-k)
                    require(chosen.setdefault(k, bit) == bit, "inconsistent pairing")
    model.update(cnf.pairing[k] for k, mode in chosen.items() if mode)
    require(highest == cnf.variables and min(model) > 0, "assignment numbering")
    for clause in cnf.rows:
        require(any((a > 0) == (abs(a) in model) for a in clause), "false positive clause")
    print("Concrete model on", len(words), "nontrivial inputs at the first cut")


def refute(case, emit):
    n, depth = case["n"], case["depth"]
    form = build(n, depth, case["words"])
    data = form.dimacs()
    require((form.variables, len(form.rows)) == (case["variables"], case["clauses"]), "dimensions")
    require(sha256(data).hexdigest() == case["cnf"], "different formula")
    proof = lzma.decompress((HERE/f"{n}.lrat.xz").read_bytes())
    a, h = verify(form.rows, form.variables, io.BytesIO(proof))
    require((a, h) == (case["additions"], case["hints"]), "proof statistics")
    if emit:
        for suffix, blob in (("cnf", data), ("lrat", proof)):
            with (emit/f"{n}.{suffix}").open("xb") as f:
                f.write(blob)
    print("Verified", n, "wires at depth", depth, "with", a, "additions and", h, "hints", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--emit", type=Path, help="new directory for DIMACS and plain LRAT")
    args = cli.parse_args()
    if args.emit:
        args.emit.mkdir()
    cases = json.loads((HERE/"cases.json").read_text())
    require([(r["n"], r["depth"]) for r in cases] == TARGETS, "case list")
    for case in cases:
        positive(case["n"], case["depth"]+1)
        refute(case, args.emit)
    print("Six controls completed. No eighteen-wire exclusion follows.")


if __name__ == "__main__":
    main()
