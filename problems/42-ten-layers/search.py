#!/usr/bin/env python3
"""Optional resumable search. Only checked models or replayed proofs are decisive.

The search refines a subset of reachable binary words. Its state file is also
sufficient to reconstruct the formula for a separately checked refutation.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import json
import lzma
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True

import check
import filters
import lrat
from projections import apply, errors, require
from suffix import Formula, chain, outputs, relabel, window


def save(path, data):
    tmp = path.with_suffix(path.suffix+".tmp")
    tmp.write_bytes(data)
    tmp.replace(path)


def rows(layers):
    return "".join(" ".join(f"{i+1},{j+1}" for i, j in row)+"\n" for row in layers)


@lru_cache(maxsize=1)
def images():
    from subsumption import prefixes
    return prefixes()


def open_case(args):
    if args.fourth is not None:
        import fourth
        require(args.wires == 18 and 0 <= args.fourth < fourth.TOTAL,
                "expected a zero-based 18-wire fourth label in 0..187")
        return [list(row) for row in fourth.prefixes()[args.fourth]]
    if args.image is not None:
        require(args.wires == 18 and 0 <= args.image < 130,
                "expected a zero-based 18-wire image label in 0..129")
        return [list(row) for row in images()[args.image]]
    if args.index is not None:
        names = filters.representatives(args.wires)[1]
        require(1 <= args.index <= len(names), "bad one-based filter index")
        return [sorted(row) for row in filters.network(names[args.index-1])]
    text = args.prefix.read_text(encoding="ascii").splitlines()
    k = len(text) if args.layers is None else args.layers
    require(1 <= k <= len(text), "bad prefix length")
    return check.parse_rows(text[:k], args.wires, k)


def restore(suffix, order):
    """Untangle a completion from the permuted cut onto the actual wires."""
    pos = list(order)
    result = []
    for row in suffix:
        new = []
        for i, j in row:
            if pos[i] > pos[j]:
                pos[i], pos[j] = pos[j], pos[i]
            new.append((pos[i], pos[j]))
        result.append(sorted(new))
    return result


def fails(suffix, word, n):
    final = apply(suffix, [(word >> i) & 1 for i in range(n)])
    return bool(errors(final))


def model(formula, output):
    positive = {int(z) for line in output.splitlines() if line.startswith(b"v ")
                for z in line[2:].split() if int(z) > 0}
    tail = [[] for _ in range(formula.d)]
    for (t, i, j), gid in formula.gates.items():
        if gid in positive:
            tail[t].append((i, j))
    return check.parse_rows(rows(tail).splitlines(), formula.n, formula.d)


def screened():
    """The 411 unfinished conflict-limited runs, in prefixes.txt order."""
    data = json.loads(lzma.decompress(Path(__file__).with_name("screened.json.xz").read_bytes()))
    require(len(data) == 411 and all(x["status"] == "open" for x in data),
            "bad screening ledger")
    return data


def audit_screened():
    keys = filters.representatives(18)[1]
    records = screened()
    require(len(keys) == len(records), "bad checkpoint count")
    for key, entry in zip(keys, records):
        prefix = [sorted(row) for row in filters.network(key)]
        order = entry["instance"]["order"]
        require(entry["instance"] == dict(wires=18, depth=10, prefix=rows(prefix),
                                          order=order), "screened prefix mismatch")
        domain = relabel(outputs(18, prefix), order)
        used = entry["used"]
        require(used and len(used) == len(set(used)) and set(used) <= domain,
                "bad test set in screening ledger")
    print("Verified the domains and saved subsets for all 411 open cases.", flush=True)


def run(args):
    n, depth, root = args.wires, args.depth, args.work
    require(2 <= n <= 18 and args.batch > 0 and args.start > 0 and args.conflicts > 0,
            "invalid search parameters")
    require(args.prefix is not None or args.layers is None, "--layers needs --prefix")
    prefix = open_case(args)
    d = depth - len(prefix)
    require(d >= 2, "use at least two remaining layers")
    words = outputs(n, prefix)
    # Identity always works. The dynamic program is optional and quadratic.
    state = root/"state.json"
    old = json.loads(state.read_text()) if state.exists() else None
    if args.screened:
        require(args.index is not None and n == 18 and depth == 10,
                "--screened requires --index at width 18 and depth 10")
        if old is None:
            old = screened()[args.index-1]
    if old is not None:
        order = tuple(old["instance"]["order"])
    else:
        order = chain(words, n) if len(words) <= 1800 else tuple(range(n))
    domain = relabel(words, order)

    def key(x):
        a, b = window(x, n)
        return b-a, x

    tests = sorted((x for x in domain if key(x)[0]), key=key)
    root.mkdir(exist_ok=True, parents=True)
    info = dict(wires=n, depth=depth, prefix=rows(prefix), order=list(order))
    if old is not None:
        require(old["instance"] == info, "different instance in this directory")
        used = old["used"]
        require(len(used) == len(set(used)) and set(used) <= domain, "bad saved words")
    else:
        used = tests[:args.start]
    cnf, drat, lr = (root/name for name in ("test.cnf", "test.drat", "proof.lrat"))
    packed = root/"proof.lrat.xz"
    result = root/"witness.txt"

    def remember(status, **data):
        payload = dict(instance=info, used=used, status=status, **data)
        save(state, (json.dumps(payload, indent=1)+"\n").encode("ascii"))

    if result.exists():
        layers = check.read_network(result, n, depth)
        require(rows(layers[:len(prefix)]) == rows(prefix), "wrong prefix in witness")
        check.check(n, layers)
        remember("verified sorter")
        return
    if args.replay and not packed.exists():
        sys.exit("no completed proof or witness in this checkpoint")

    while True:
        f = Formula(n, d)
        for x in used:
            f.add_word(x)
        print(f"Testing {len(used)}/{len(tests)} nontrivial words, "
              f"{len(f.clauses)} clauses", flush=True)
        if packed.exists():
            with lzma.open(packed, "rb") as proof:
                additions, hints = lrat.verify(f.clauses, f.variables, proof)
            remember("verified exclusion", additions=additions, hints=hints)
            print(f"Prefix excluded at depth {depth} by {additions} verified LRAT additions")
            return

        remember("open", conflicts_per_call=args.conflicts)
        with cnf.open("w", encoding="ascii") as stream:
            f.dump(stream)
        answer = subprocess.run([args.solver, "-c", str(args.conflicts),
                                 str(cnf), str(drat)], stdout=subprocess.PIPE)
        save(root/"solver.txt", answer.stdout)
        if answer.returncode == 0 and b"UNKNOWN" in answer.stdout:
            print("Open. Conflict limit reached. Resume with a larger --conflicts value.")
            return
        if answer.returncode == 20 and b"s UNSATISFIABLE" in answer.stdout:
            remember("unverified solver report", dimacs_sha256=sha256(cnf.read_bytes()).hexdigest())
            trim = subprocess.run([args.trim, str(cnf), str(drat), "-L", str(lr)],
                                  stdout=subprocess.PIPE)
            save(root/"trim.txt", trim.stdout)
            require(trim.returncode == 0 and b"s VERIFIED" in trim.stdout, "trimming failed")
            # No UNSAT status is accepted until the regenerated CNF is refuted.
            with lr.open("rb") as proof:
                lrat.verify(f.clauses, f.variables, proof)
            save(packed, lzma.compress(lr.read_bytes(), preset=2))
            continue
        require(answer.returncode == 10 and b"s SATISFIABLE" in answer.stdout,
                "solver error or inconclusive response")
        tail = model(f, answer.stdout)
        bad = [x for x in tests if fails(tail, x, n)]
        require(set(used).isdisjoint(bad), "solver model failed a required word")
        if not bad:
            layers = list(prefix) + restore(tail, order)
            data = rows(layers)
            check.check(n, check.parse_rows(data.splitlines(), n, depth))
            save(result, data.encode("ascii"))
            remember("verified sorter")
            return
        print(f"{len(bad)} counterexamples in full prefix image", flush=True)
        used.extend(bad[:args.batch])
        remember("open", conflicts_per_call=args.conflicts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--wires", type=int, default=18)
    parser.add_argument("--depth", type=int, default=10)
    parser.add_argument("--work", type=Path, required=True, help="dedicated checkpoint directory")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--index", type=int, help="one-based representative index")
    source.add_argument("--image", type=int, help="zero-based three-layer label in image-cases.txt")
    source.add_argument("--fourth", type=int, help="zero-based four-layer label in fourth-cases.txt")
    source.add_argument("--prefix", type=Path, help="path to one-based matching list")
    parser.add_argument("--layers", type=int, help="use only this many rows of --prefix")
    parser.add_argument("--conflicts", type=int, default=100000)
    parser.add_argument("--start", type=int, default=200)
    parser.add_argument("--batch", type=int, default=12)
    parser.add_argument("--screened", action="store_true",
                        help="start new work from the bundled open checkpoint for --index")
    parser.add_argument("--solver", default="cadical")
    parser.add_argument("--trim", default="drat-trim")
    parser.add_argument("--replay", action="store_true", help="only check a final artifact")
    run(parser.parse_args())
