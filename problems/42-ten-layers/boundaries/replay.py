"""Replay the boundary tests, with no network connection or external SAT solver."""
from copy import deepcopy
import json
from pathlib import Path
import sys

import certify
import controls
import family
import models
import query_tests
from tails import analyze, certificate, chain, check, image, profile, read, run, unite

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "networks"
sys.path.insert(0, str(HERE.parent))
import check as scalar


def one_based(rows):
    return [[[a+1, b+1] for a, b in layer] for layer in rows]


def fails(fn):
    try:
        fn()
    except ValueError:
        return
    raise ValueError("accepted a corrupted object")


def signed(n, rows, name, positive=False, pins=False):
    """Regenerate and independently validate the stored inputs or rows."""
    data = json.loads((HERE / (name + ".json")).read_text())
    generated = certificate(n, rows, pins)
    if not positive:
        generated = dict(generated, squares=sorted(generated["squares"]))
        data["squares"].sort()
    check(generated == data, f"changed {name} evidence")
    source = one_based(rows)
    certify.verify(n, source, data)
    fails(lambda: certify.verify(n+1, source, data))
    modified = deepcopy(data)
    if positive:
        check("rows" in data, "expected a completion")
        modified["rows"][1].append(modified["rows"][1][0])
        fails(lambda: certify.verify(n, source, modified))
        fails(lambda: certify.verify(n, source, {"n": n, "rows": [[], []]}))
        finish = tuple(tuple((i-1, j-1) for i, j in row) for row in data["rows"])
        scalar.check(n, rows + finish)
    else:
        check("squares" in data, "expected an obstruction")
        modified["squares"][0][2] = modified["squares"][0][1]
        fails(lambda: certify.verify(n, source, modified))
        incomplete = {"n": n, "squares": data["squares"][:1]}
        fails(lambda: certify.verify(n, source, incomplete))
        print(f"{name} passed with {len(data['squares'])} squares")


def filters():
    for n in (*range(9, 20), 24, 40, 73, 100):
        family.check_family(n)
        full = family.target(n)
        answer, proof = analyze(profile(n, full))
        check(answer is None, "family unexpectedly extends")
        data = [(n-1-x.bit_count(), (1 << i) | (1 << j)) for x, i, j in proof]
        check(certify.impossible(n, data), "family certificate")
        core = {u | m for u, i, j in proof for m in (0, 1 << i, 1 << j, (1 << i) | (1 << j))}
        core.difference_update(chain(n, k) for k in range(n+1))
        check(core <= full and len(proof) <= n+3 and len(core) <= n+21, "family bounds")
    n = 18
    nine = read(INPUT / "9.txt", 9)
    prefix = read(HERE / "eighteen.txt", n)
    suffix = read(HERE / "finish.txt", n)
    check(len(nine) == 7 and sum(map(len, nine)) == 25, "wrong parity sorter")
    check(prefix == family.eighteen(nine), "parity construction")
    check(len(prefix) == 11 and sum(map(len, prefix)) == 78, "prefix dimensions")
    check(suffix == tuple(family.three(n)), "three-layer extension")
    words = image(n, prefix)
    check(set(words) == family.target(n), "the 38-word image")
    check(len(family.critical(n)) == 14, "critical words")
    for w in words:
        check(certify.simulate(n, one_based(prefix), w) == w, "missing fixed point")
    check(family.exhaustive_core(n) == 11552, "residual matchings")
    check(len(list(family.covers(n))) == 14, "disjoint sets of necessary words")
    for dropped, pair in family.covers(n):
        for w in words.keys() - dropped:
            result = certify.simulate(n, one_based(pair), w)
            check(result == chain(n, n-w.bit_count()), "independent cover check")
    print("Checked 38 states, 14 necessary groups and all 11552 residual row pairs")
    signed(n, prefix, "eighteen")
    direct = models.accepts(n, words, suffix)
    compact = models.accepts(n, words, suffix, eliminate=True)
    print("Three-layer model counts", direct, compact)
    certify.sort_check(n, one_based(prefix + suffix))
    scalar.check(n, prefix + suffix)


def marked_prefix():
    """Put the old first pair at the ends and track orientations after every gate."""
    rows = read(INPUT / "pinpairs18.txt", 18)
    check(len(rows) == 30, "source for the marked example")
    labels = list(range(18))
    labels[1], labels[17] = labels[17], labels[1]
    for row in rows[:-3]:
        layer = []
        for i, j in row:
            labels[i], labels[j] = sorted((labels[i], labels[j]))
            layer.append((labels[i], labels[j]))
        yield tuple(sorted(layer))


def projections():
    n = 18
    prefix = read(HERE / "marked.txt", n)
    check(prefix == tuple(marked_prefix()) and (0, 17) in prefix[0], "marked prefix")
    summaries, counts = [], []
    combined = set()
    for wire, value in ((0, 0), (17, 1)):
        part = image(n, prefix, (wire, value))
        counts.append(len(part))
        combined.update(part)
        data = profile(n, part)
        summaries.append(data)
        pair, _ = analyze(data)
        check(pair is not None, "one of the pinned instances failed")
        for w in part:
            check(run(run(w, pair[0]), pair[1]) == chain(n, n-w.bit_count()),
                  "incorrect pin completion")
        # Erase the permanently fixed extreme and check all 2^17 inputs.
        shift = int(wire == 0)
        small = tuple(tuple((i-shift, j-shift) for i, j in row if wire not in (i, j))
                      for row in prefix + pair)
        physical = one_based(small)
        certify.validate(17, physical)
        certify.sort_check(17, physical)
    check(counts == [22, 23] and len(combined) == 25, "pinned counts")
    check(combined == set(image(n, prefix)), "missing marked states")
    check(analyze(unite(*summaries))[0] is None, "unexpected common pair")
    signed(n, prefix, "marked", pins=True)
    print("Both 17-wire projections finish separately on all 131072 inputs")


def main():
    small = [(2, 2), (7, 6), (44, 27), (581, 165), (19334, 1100)]
    for n, expected in enumerate(small, 2):
        check(controls.closure(n) == expected, "two-layer exhaustive control")
    check(controls.marked() == (1081, 51, 34), "projection control")
    triples = [(2, 8, 2, 15), (7, 48, 7, 162), (44, 500, 44, 3685),
               (581, 5408, 525, 77237)]
    for n, expected in enumerate(triples, 2):
        check(models.all_three(n) == expected, "three-layer exhaustive control")
    query_tests.run_tests()
    smoke = read(INPUT / "18.txt", 18)
    check(len(smoke) == 11 and sum(map(len, smoke)) == 78, "upper bound dimensions")
    scalar.check(18, smoke)
    signed(18, smoke[:-2], "reference", positive=True)
    filters()
    projections()
    print("All boundary checks passed. The unrestricted depth question remains open.")


if __name__ == "__main__":
    main()
