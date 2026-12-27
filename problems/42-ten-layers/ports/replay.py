"""Replay the integer identities, both boundary algorithms and six SAT proofs."""
import argparse
import hashlib
import io
import json
import lzma
from pathlib import Path
import sys

from affine import audit as signed_tests
from audit import audit
from dimensions import audit as dimension_tests
from formula import Formula, generate, require
from profiles import anchor, block_form, matching, obstruction, play

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE))
from check import check, read_network
from lrat import verify


CASES = [(5, 4), (6, 4), (7, 5), (8, 5), (9, 6), (10, 6)]


def reference(n, depth):
    """Relabel the first matching across two halves and erase inactive gates."""
    source = read_network(BASE/"networks"/f"{n}.txt", n, depth)
    label = [-1]*n
    for t, (i, j) in enumerate(source[0]):
        label[i], label[j] = t, n-1-t
    if n % 2:
        label[label.index(-1)] = n//2
    require(sorted(label) == list(range(n)), "initial matching")
    states = set(range(1 << n))
    result = []
    for original in source:
        layer = []
        for i, j in original:
            a, b = sorted((label[i], label[j]))
            label[i], label[j] = a, b
            if any(x >> a & 1 and not x >> b & 1 for x in states):
                layer.append((a, b))
        result.append(tuple(sorted(layer)))
        states = {play(x, layer) for x in states}
    require(label == list(range(n)), "renaming changed the output order")
    require(block_form(n, *result[-2:]), "normal form")
    check(n, result)
    return result


def positive(n, d):
    """Set every variable from a verified sorter, including all absence witnesses."""
    rows = reference(n, d)
    first, second = [matching(n, e) for e in rows[:2]]
    f = Formula(n, d)
    model = {1}
    for gates, row in zip(f.rows, rows):
        model.update(gates[i, j] for i, j in enumerate(matching(n, row)))
    model.update(f.final[j] for i, j in rows[-1])
    m, full = n//2, (1 << n)-1
    actual = {play(play(x, rows[0]), rows[1]) for x in range(1 << n)}
    paths = 0
    for word in range(1 << n):
        if word == anchor(n, n-word.bit_count()):
            continue
        base = f.nv
        f.item(word)
        witness = obstruction(first, second, word)
        require((witness is None) == (word in actual), "wrong reachability")
        base += 1
        if witness:
            model.add(base)
        marks = set(witness[1] if witness and witness[0] == "marked" else ())
        paths += bool(marks)
        if word & ((1 << m)-1) and (~word & full) >> (n-m):
            for i in range(n):
                base += 1
                if i in marks:
                    model.add(base)
            for i in range(n):
                if bool(word >> i & 1) != (i >= n-m):
                    base += 1
                    j = second[i]
                    if i in marks and not (word >> i ^ word >> j) & 1:
                        model.add(base)
        start = (word & -word).bit_length()-1
        stop = (word ^ full).bit_length()
        x = word
        for layer in rows[2:-1]:
            x = play(x, layer)
            for i in range(start, stop):
                base += 1
                if x >> i & 1:
                    model.add(base)
        require(base == f.nv, "assignment numbering")
    require(f.decode(model) == rows, "model disagrees with the reference")
    for c in f.clauses:
        require(any((a > 0) == (abs(a) in model) for a in c), ("falsified clause", n, c))
    print("Model", n, d, "reached", len(actual), "path witnesses", paths, flush=True)


def negative(n, d, emit):
    record = json.loads((HERE/f"{n}.json").read_text())
    require((record["n"], record["d"]) == (n, d), "wrong instance")
    f = generate(n, d, record["words"])
    dimacs = f.dimacs()
    require((f.nv, len(f.clauses)) == (record["variables"], record["clauses"]), "dimensions")
    require(hashlib.sha256(dimacs).hexdigest() == record["sha256"], "formula digest")
    proof = lzma.decompress((HERE/f"{n}.lrat.xz").read_bytes())
    additions, hints = verify(f.clauses, f.nv, io.BytesIO(proof))
    require((additions, hints) == (record["additions"], record["hints"]), "proof counts")
    if emit:
        for suffix, data in (("cnf", dimacs), ("lrat", proof)):
            with (emit/f"{n}.{suffix}").open("xb") as stream:
                stream.write(data)
    print("Refutation", n, d, "additions", additions, "hints", hints, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="new directory for DIMACS and plain LRAT")
    args = parser.parse_args()
    if args.emit:
        args.emit.mkdir()
    for n in range(2, 7):
        print("Integer identities", n, *signed_tests(n), flush=True)
    audit()
    dimension_tests()
    for n, d in CASES:
        positive(n, d+1)
        negative(n, d, args.emit)
    print("All six lower-depth proofs verified. The 18-wire depth is still open.")


if __name__ == "__main__":
    main()
