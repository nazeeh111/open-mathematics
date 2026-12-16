#!/usr/bin/env python3
"""Independent finite checks for the Wang audit, using only the standard library."""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PDF = "6e091d5d794c996ea306647fb6bfebc47a73fb819f252025b9be1300c11cfbf8"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def verify_source(folder, pdf):
    if sha256(pdf.read_bytes()).hexdigest() != PDF:
        raise ValueError("wrong manuscript bytes")
    expected = {"SHA256SUMS.txt": 64, "evidence/sources.sha256": 52}
    for filename, total in expected.items():
        checked = set()
        for record in (folder / filename).read_text(encoding="utf8").splitlines():
            digest, name = record.split(maxsplit=1)
            path = (folder / name).resolve()
            require(folder.resolve() in path.parents and path not in checked, name)
            require(sha256(path.read_bytes()).hexdigest() == digest, name)
            checked.add(path)
        require(len(checked) == total, filename)
        print(f"{filename} verified {total} files")


def roots(n, value):
    """Compute both Bellman optima from truth tables, without a supplied tree."""
    truth = tuple(int(value(x)) for x in range(1 << n))
    require(set(truth) == {0, 1}, "constant table")
    costs = {}
    shortest = [n + 1] * 2
    certificates = [[], []]

    @lru_cache(None)
    def visit(mask, ones):
        if mask == (1 << n) - 1:
            bit = truth[ones]
            depth, leaves = 0, 1
        else:
            options = {}
            bit = -1
            for i in range(n):
                flag = 1 << i
                if mask & flag:
                    continue
                a, b, left = visit(mask | flag, ones)
                c, d, right = visit(mask | flag, ones | flag)
                constant = left if left == right else -1
                choice = (0, 1) if constant >= 0 else (1 + max(a, c), b + d)
                options[i] = choice
                bit = constant
            depth, leaves = (min(z[t] for z in options.values()) for t in (0, 1))
            if not mask:
                costs.update(options)
        if bit >= 0 and mask.bit_count() <= shortest[bit]:
            term = [i + 1 if ones >> i & 1 else -i - 1 for i in range(n) if mask >> i & 1]
            if len(term) < shortest[bit]:
                certificates[bit].clear()
                shortest[bit] = len(term)
            certificates[bit].append(term)
        return depth, leaves, bit

    depth, leaves, bit = visit(0, 0)
    require(visit.cache_info().currsize == 3**n and bit == -1, "incomplete subcube table")
    return dict(n=n, cells=3**n, depth=depth, leaves=leaves,
                forced_depth=[costs[i][0] for i in range(n)],
                forced_leaves=[costs[i][1] for i in range(n)],
                shortest=[sorted(c) for c in certificates])


def check_endpoints():
    supports = [(2, 4), (1, 3, 4), (1, 4, 5), (1, 3, 6),
                (2, 3, 6), (1, 5, 6), (3, 5, 6)]
    masks = [sum(1 << (j - 1) for j in s) for s in supports]
    six = roots(6, lambda x: any(x & m == m for m in masks))
    nine = roots(9, lambda x: (x & 3) == 3 or (bool(x & 12) and (x >> 4).bit_count() >= 3))
    require(six["forced_depth"] == [5, 6, 5, 6, 6, 6], "depth vector")
    require(six["shortest"] == [[[-4, -6]], [[2, 4]]], "shortest literals")
    require(nine["forced_leaves"] == [79, 79, 81, 81, 76, 76, 76, 76, 76], "leaf vector")
    used = {abs(i) for signs in nine["shortest"] for term in signs for i in term}
    require(used == {1, 2, 3, 4}, "support of short certificates")
    return six, nine


def check_tree_rule():
    """One abstract group of three copies in Appendix B.7–B.8."""
    # Each copy has a fixed one-bit local record. The prescribed active
    # copy has to beat every inactive one. Among actives the smaller wins.
    pairs = [(0, 1), (0, 2), (1, 2)]
    cases = matches = charges = 0
    for legs in product(range(3), repeat=3):
        # 0 means inactive, 1 and 2 signal a required register value.
        live = {i for i, v in enumerate(legs) if v}
        if not live:
            continue
        for assignment in product(range(2), repeat=6):
            winners = {}
            reasons = []
            for i, v in enumerate(legs):
                if v and assignment[i] != v - 1:
                    reasons.append(i)
            for (i, j), val in zip(pairs, assignment[3:]):
                winner, loser = (j, i) if val else (i, j)
                winners[frozenset((i, j))] = winner
                if i in live or j in live:
                    intended = i if i in live else j
                    if winner != intended:
                        reasons.append(loser)
            require(set(reasons) <= live, "a mismatch lost its marker")
            charges += len(reasons)
            for marked in range(1, 8):
                picked = [i for i in range(3) if marked >> i & 1]
                if not live.intersection(picked):
                    continue
                cases += 1
                if reasons:
                    continue
                matches += 1
                win = picked[0]
                for other in picked[1:]:
                    win = winners[frozenset((win, other))]
                require(win in live, "tournament dropped all active markers")
    return dict(cases=cases, matches=matches, charges=charges)


def budgets():
    # Exact inequalities in the contraction and the seed bound. The
    # large example uses exponents only. It represents no built graph.
    require(60**3 <= 2**20 and 2 * 60**3 <= 79**3, "three contractions")
    require(3540 * 79 <= 300 * 50 * (79 - 60), "initial tail")
    require(2 * (60 + 100 * 300) == 60120, "batch constant")
    j = 2**56
    H = 16 * j**4
    bits = H.bit_length()
    s1 = 2**33 * bits
    logK_upper = 2 + s1 * bits
    require(logK_upper <= j, "seed exponent")
    require(3930 >= 21 * 187 and 693 == 21 * 33, "batch exponents")
    return dict(j=j, seed_reveals=s1, log_K0_upper=logK_upper,
                reads_constant=60120, power=21)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--external", type=Path, help="Wang checkout at cb1a5518")
    args = parser.parse_args()
    if args.external:
        verify_source(args.external / "DecisionTreesLean",
                      args.external / "papers/09_cost_of_returning_decision_tree.pdf")
    record = dict(roots=check_endpoints(), group=check_tree_rule(), budgets=budgets())
    encoded = (json.dumps(record, sort_keys=True, indent=2) + "\n").encode()
    require((HERE / "checks.json").read_bytes() == encoded, "certificate drift")
    print(f"Verified {sum(z['cells'] for z in record['roots'])} subcubes and "
          f"{record['group']['cases']} marked cases, plus the batch and seed constants")


if __name__ == "__main__":
    main()
