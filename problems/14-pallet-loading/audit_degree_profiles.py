"""Validate the canonical degree theorem, examples and finite profile test.

The default run uses no external data. The optional fixed Cover IIIB replay
uses --cover DIR --five EXE --profiles EXE. Compile the two C++ programs
five.cpp and check_degree_profiles.cpp for those executables.
"""
import argparse
from collections import Counter
from itertools import accumulate, combinations_with_replacement
from math import gcd
from pathlib import Path
from random import Random
import subprocess

from audit_saturated_lines import placements
from compare_cover import geometry, inputs
from degree_profiles import canonical, finite_witness, verify, verify_short
import saturated_lines as sl


def small():
    rng = Random(643121)
    thresholds = triples = 0
    for _ in range(200):
        u = rng.randint(1, 15)
        v = rng.randint(1, 15)
        H = rng.randint(1, 8*v)
        p = rng.randint(1, 7)
        lists = {}
        for d in combinations_with_replacement(range(H//v+1), p):
            c = sum((H-x*v)//u for x in d)
            lists.setdefault(sum(d), []).append((c, tuple(accumulate(d))))
        for J, options in lists.items():
            low = min(c for c, _ in options)
            high = max(c for c, _ in options)
            for target in range(low, high+2):
                profile = canonical(H, u, v, p, J, target)
                thresholds += 1
                if target > high:
                    assert profile is None
                    continue
                assert 1 <= len(profile) <= 3
                triples += len(profile) == 3
                d = tuple(i for i, count in profile for _ in range(count))
                prefix = tuple(accumulate(d))
                assert d == tuple(sorted(d))
                assert (sum((H-x*v)//u for x in d), prefix) in options
                assert sum((H-x*v)//u for x in d) >= target
                assert all(c < target or all(x <= y for x, y in zip(sums, prefix))
                           for c, sums in options)
    print("Canonical targets", thresholds, "lists with three degrees", triples)
    boards = hits = 0
    for b in range(2, 6):
        for a in range(1, b):
            if gcd(a, b) != 1:
                continue
            for W in range(b, 8):
                for H in range(b, W+1):
                    boards += 1
                    for k, l in placements(W, H, a, b):
                        if not k+l:
                            continue
                        args = W, H, a, b, k+l, k
                        proof = finite_witness(*args)
                        assert verify(*args, proof), args
                        assert verify_short(*args, finite_witness(*args, short=True))
                        hits += 1
    print("Tiny boards", boards, "attainable nonempty splits", hits)


def cover(directory, five, profiles):
    names = ("status.tsv", "closed.tsv", "87_52_11_3.txt")
    table = inputs([(directory / name).read_bytes() for name in names])
    text = "".join(" ".join(map(str, (*key, r["LB_RPA"])))+"\n"
                   for key, r in table.items())
    layouts = subprocess.run([str(five.resolve())], input=text, check=True,
                             text=True, stdout=subprocess.PIPE).stdout.splitlines()
    assert len(layouts) == len(table) == 684
    queries = []
    expected = []
    source = Counter()
    total = surviving = 0
    for (key, row), line in zip(table.items(), layouts):
        W, H, b, a = key
        dims = W, H, a, b
        n = int(row["UB_2009"])
        count, *coords = map(int, line.split())
        assert count == n-1 and len(coords) % 6 == 0
        grids = [coords[j:j+6] for j in range(0, len(coords), 6)]
        geometry(dims, count, grids)
        k = sum(r*s for x, y, u, v, r, s in grids if u == b)
        lower = *dims, count, k
        assert verify(*lower, finite_witness(*lower)), lower
        assert verify_short(*lower, finite_witness(*lower, short=True))
        queries.append(lower)
        expected.append(True)
        passed = False
        for k in range(n+1):
            total += 1
            args = *dims, n, k
            if not sl.fits(*args, rounds=1):
                continue
            proof = finite_witness(*args)
            good = proof is not None
            short = finite_witness(*args, short=True)
            assert good == (short is not None) == verify_short(*args, short)
            if good:
                assert verify(*args, proof) and sl.partition_fits(*args)
                surviving += 1
                passed = True
            queries.append(args)
            expected.append(good)
        if not passed:
            source[row["our_result"]] += 1
    assert (total, len(queries), surviving) == (94354, 684+560, 320)
    data = "".join(" ".join(map(str, q))+"\n" for q in queries)
    output = subprocess.run([str(profiles.resolve())], input=data, check=True,
                            text=True, stdout=subprocess.PIPE).stdout.splitlines()
    assert output == [str(int(v)) for v in expected]
    assert source == {"UNSAT(LB+1)": 132, "unknown": 331, "closed_by_lobato_cplex": 1}
    print("Cover IIIB lower layouts", len(layouts), "upper splits", total)
    print("Lists checked directly", len(queries), "surviving upper splits", surviving)
    print("Exclusions", sum(source.values()), dict(sorted(source.items())))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cover", "five", "profiles"):
        parser.add_argument("--"+name, type=Path)
    args = parser.parse_args()
    if len({bool(args.cover), bool(args.five), bool(args.profiles)}) != 1:
        parser.error("Supply --cover, --five and --profiles together")
    small()
    if args.cover:
        cover(args.cover, args.five, args.profiles)


if __name__ == "__main__":
    main()
