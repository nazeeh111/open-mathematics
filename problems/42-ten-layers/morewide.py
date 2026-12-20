"""Fourth-layer images on twelve wires and the split into six and twelve."""
import argparse
from collections import Counter
from pathlib import Path

from balanced import combine, reverse, transform
from check import parse_rows, read_network
from covers import instance as word_instance, words
from fourminimum import SIX
from minfour import build_at, calculate, census, controls, count_rows
from filters import network, representatives
from proofio import Progress
from projections import require, sorts
from slices import connected
from suffix import outputs
import splitchoices

ROOT = Path(__file__).resolve().parent
CASES = ("Block612", "Extra612")


def least():
    Z = words("Block612", 18)
    Y = {x >> 6 for x in Z}
    require(len(Y) == 57 and Z == combine(6, SIX, Y), "minimum product")
    require(connected(Z, 18) and reverse(6, SIX) == SIX, "minimum symmetries")
    return Y


def larger():
    result = {}
    for row in (ROOT/"networks/choices12.txt").read_text().splitlines():
        data, mapping, *layers = (field.strip() for field in row.split("|"))
        code, *words12 = map(int, data.split())
        flag, *perm = map(int, mapping.split())
        Y = set(words12)
        require(code not in result and len(perm) == 12, "bad larger case")
        require(len(words12) == len(Y) and all(0 <= x < 4096 for x in Y),
                "malformed image")
        net = parse_rows(layers, 12, 4)
        require(transform(Y, flag, perm) == outputs(12, net), "factor example")
        result[code] = Y
    require(sorted(result) == list(range(1, 11)), "incomplete factor list")
    require(Counter(map(len, result.values())) == {59: 1, 61: 1, 62: 8},
            "larger cases")
    return result


def instance(name):
    require(name in CASES, "unknown 6+12 test")
    if name == "Block612":
        return word_instance(name, 18)
    choices = larger()
    return splitchoices.instance(18, [combine(6, SIX, choices[i]) for i in sorted(choices)])


def witness():
    net = read_network(ROOT/"networks/Block612.txt", 18, 11)
    require(all(not (i < 6 <= j) for row in net[:4] for i, j in row), "crossing")
    require(outputs(18, net[:4]) == combine(6, SIX, least()), "wrong four-layer opening")
    require(sorts(18, net), "failed to sort")
    print("Block612 sorts all 262144 inputs in eleven layers.", flush=True)


def inclusion(images):
    targets = sorted(images, key=lambda Y: (len(Y), sorted(Y)))
    tests = {0: least(), **larger()}
    used = set()
    counts = Counter()
    for row in (ROOT/"proofs/Maps12.txt").read_text().splitlines():
        i, code, flag, *perm = map(int, row.split())
        require(0 <= i < len(targets) and i not in used and len(perm) == 12
                and code in tests, "twelve-wire map")
        require(transform(tests[code], flag, perm) <= targets[i], "missing subset")
        counts[code] += 1
        used.add(i)
    require(len(used) == len(images) and all(counts[j] for j in tests), "coverage")
    print("Verified inclusions", sorted(counts.items()), flush=True)


def prepare(first, last):
    """Optional partial work for --resume. No coverage assertion in this mode."""
    keys = representatives(12)[1]
    require(1 <= first <= last <= len(keys), "invalid filter interval")
    progress = Progress()
    binary = build_at(ROOT, "minfour")
    try:
        for i in range(first, last+1):
            X = outputs(12, network(keys[i-1]))
            request = " ".join(map(str, (12, 62, len(X), *sorted(X)))) + "\n"
            text = calculate(binary, 12, i, request.encode("ascii"), progress)
            require(text.splitlines()[-1].split() == ["done", "12", str(count_rows(12, X))],
                    "truncated fourth-layer preparation")
            print("Prepared filter", i, "of", len(keys), flush=True)
    finally:
        binary.unlink(missing_ok=True)
    print("Partial preparation only. Run replay.py --resume --stage wide12 to check it.")


def audit(progress=None):
    splitchoices.controls()
    witness()
    binary = build_at(ROOT, "minfour")
    try:
        controls(binary)
        total, maximal, counts, images = census(binary, 12, 62, progress)
        require(min(map(len, images)) == 57, "wrong minimum")
        inclusion(images)
    finally:
        binary.unlink(missing_ok=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", type=int, nargs=2, metavar=("FIRST", "LAST"))
    args = parser.parse_args()
    if args.prepare:
        prepare(*args.prepare)
    else:
        audit()
