#!/usr/bin/env python3
"""Offline replay for rank incidence and projection tests. No installed packages required."""
import argparse
import hashlib
import sys
from functools import partial
from pathlib import Path

if not __debug__ or sys.version_info < (3, 10):
    sys.exit("Run Python 3.10 or newer without -O.")

import json

import finish
import independent
import prices
import small
import witnesses
from three_layers import Compact, image, solve, summarize, ending_ok
from check import check, read_network

HERE = Path(__file__).resolve().parent
FILES = ["three_layers.py", "proof.py", "prices.py", "finish.py", "independent.py",
         "replay.py", "small.py", "witnesses.py", "seven.json", "assembled18.txt",
         "../check.py", "../networks/LICENSE"]
FILES.extend(f"../networks/{n}.txt" for n in range(3, 19))


def signatures():
    h = hashlib.sha256()
    for name in FILES:
        h.update(name.encode() + b"\0")
        h.update(hashlib.sha256((HERE / name).read_bytes()).digest())
    return h.hexdigest()


def multisets():
    print("Multisets", *prices.audit_prices())


def bounds():
    rows = witnesses.audit_windows()
    assert rows == [(3, 4, 2, 10), (4, 8, 4, 20), (5, 9, 8, 40), (6, 9, 9, 45)]
    for h, separate, linked, checked in rows:
        print(f"{h} layers, {separate} sites separately, {linked} linked, {checked} swap checks")


def exhaustive():
    counts = [independent.exhaustive(n) for n in range(2, 5)]
    assert counts == [(2, 16, 8, 2, 0), (7, 448, 84, 7, 0), (44, 44000, 2200, 44, 0)]
    print("All prefix images through width four", counts)


def ranking():
    counts = [independent.ranks(n) for n in range(1, 6)]
    assert counts == [(1, 1), (16, 15), (288, 159), (12000, 3593), (648960, 70185)]
    print("Rank assignments compared with scalar simulation", sum(v[0] for v in counts))


def reject(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("corrupt proof accepted")


def certificates():
    trials, _ = small.representatives(7)
    proofs = json.loads((HERE / "seven.json").read_text(encoding="ascii"))
    assert len(proofs) == len(trials) == 16
    for prefix, proof in zip(trials, proofs):
        assert finish.verify(7, prefix, proof) is None
        again = finish.proof_for(7, prefix)
        assert finish.verify(7, prefix, again) is None
    assert sum(len(p["cuts"]) for p in proofs) == 12
    assert sum(len(p["tree"]) for p in proofs) == 26
    i = next(j for j, p in enumerate(proofs) if len(p["tree"]) == 9)
    proof = proofs[i]
    for wrong in (dict(proof, cuts=proof["cuts"]*2),
                  dict(proof, cuts=[[0]]), dict(proof, tree=proof["tree"][:-1]),
                  dict(proof, tree=[0]), dict(proof, tree=proof["tree"]+[0])):
        reject(lambda: finish.verify(7, trials[i], wrong))
    reject(lambda: finish.verify(7, trials[i], {"ending": ["", "", ""]}))
    print("Sixteen width-seven refutations verified, six damaged records rejected")


def lower(n):
    expected = {7: (7, 74, 16, 1, 16, 4, 27, 6), 9: (9, 700, 41, 2620, 107420, 0, 0, 0)}
    result = small.whole(n)
    assert result == expected[n]
    print(f"Full enumeration at width {n}", *result[1:])


# Width, depth, words, variables, initial clauses, jumps, last size, full size
TABLE = [
    (3, 3, 8, 5, 7, 0, 3, 3),
    (4, 3, 16, 9, 34, 6, 5, 5),
    (5, 5, 13, 14, 55, 9, 6, 10),
    (6, 5, 18, 20, 105, 21, 7, 12),
    (7, 6, 19, 27, 164, 24, 8, 17),
    (8, 6, 20, 35, 240, 33, 8, 20),
    (9, 7, 31, 43, 336, 57, 12, 27),
    (10, 7, 38, 51, 407, 76, 11, 31),
    (11, 8, 36, 59, 507, 75, 12, 36),
    (12, 8, 40, 67, 644, 90, 14, 41),
    (13, 9, 48, 75, 691, 99, 15, 48),
    (14, 9, 51, 83, 802, 113, 17, 54),
    (15, 9, 54, 91, 901, 122, 18, 60),
    (16, 9, 61, 99, 996, 131, 19, 65),
    (17, 10, 68, 107, 1116, 160, 23, 76),
    (18, 11, 56, 115, 1223, 133, 21, 82),
]


def reference(n):
    expected = TABLE[n-3]
    depth = expected[1]
    reference = read_network(HERE.parent / "networks" / f"{n}.txt", n, depth)
    prefix = reference[:-3]
    words = image(n, prefix)
    s = summarize(n, words)
    f = Compact(s)
    ending, negative = solve(s)
    assert negative is None and ending is not None
    stats = (n, depth, len(words), len(f.names)-1, f.initial, sum(map(len, s.jumps)),
             sum(map(len, ending)), sum(map(len, prefix+ending)))
    assert stats == expected
    assert ending_ok(words, reference[-3:]) and ending_ok(words, ending)
    checked = finish.verify(n, prefix, {"ending": [finish.describe(a) for a in ending]})
    assert checked == ending
    if n == 18:
        witness = read_network(HERE / "assembled18.txt", n, depth)
        assert witness == prefix + ending
        check(n, reference)
        check(n, witness)
    elif n in (9, 17):
        check(n, reference)
        check(n, prefix+ending)
    print("Completion checked", *stats)


def replay(path=None):
    jobs = [("prices", multisets), ("linked", bounds), ("negative", certificates),
            ("images", exhaustive), ("permutations", ranking)]
    jobs.extend((f"lower-{n}", partial(lower, n)) for n in (7, 9))
    jobs.extend((f"construction-{n}", partial(reference, n)) for n in range(3, 19))
    done = 0
    if path is not None:
        names = [key for key, _ in jobs]
        checksum = signatures()
        if path.exists():
            blob = path.read_bytes()
            if not blob.endswith(b"\n"):
                sys.exit("Incomplete checkpoint line. Use a fresh path.")
            rows = blob.decode("ascii").splitlines()
            if not rows or rows[0] != checksum or rows[1:] != names[:len(rows) - 1]:
                sys.exit("Wrong files or nonconsecutive checkpoint. Use a fresh path.")
            done = len(rows) - 1
        else:
            with path.open("x", encoding="ascii") as f:
                print(checksum, file=f)
    if done:
        print(f"Trusting {done - 1} local results. Repeating {jobs[done - 1][0]}.")
    for i in range(max(done - 1, 0), len(jobs)):
        key, action = jobs[i]
        action()
        sys.stdout.flush()
        if path is not None and i >= done:
            with path.open("a", encoding="ascii") as f:
                print(key, file=f)
    print("All 23 checks passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, help="optional trusted local progress file")
    replay(parser.parse_args().state)
