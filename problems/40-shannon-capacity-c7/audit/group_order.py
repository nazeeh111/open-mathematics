#!/usr/bin/env python3
"""Show why the numerical totals alone do not assign group roles.

The grouped rows must be read from their terminals. This control was
suggested by an independent review of Theorem 10.3.
"""
from collections import Counter
import gzip
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError("assertions required")


def read(name):
    path = ROOT / (name + ".json")
    if path.is_file():
        return json.loads(path.read_bytes())
    return json.loads(gzip.decompress(path.with_suffix(".json.gz").read_bytes()))


def inspect(groups):
    doc = read("marks/ingredients")
    slots = {(s, x): y for s, x, y in read("matching/slots")}
    # Expand only concatenations. An opaque sum is the same factor exactly
    # when its node identifier is equal. Slot boundaries stay visible.
    parts = []
    for j, (op, *args) in enumerate(doc["grammar"]):
        parts.append(parts[args[0]] + parts[args[1]] if op == "x" else (j,))
    rows = []
    for b, block in enumerate(doc["blocks"]):
        for _, triple, _ in block:
            rows.append((b, [parts[slots.get((s, x), x)] for s, x in enumerate(triple)]))
    assert len(rows) == 6329
    case = {("markP", "*"): 0, ("markQ", "markP"): 1, ("markQ", "markQ"): 2}
    wrong = 0
    sequence = Counter()
    for group in groups:
        s, t = group["slots"]
        labels = []
        correct, assumed = Counter(), Counter()
        for row, guessed in zip(group["rows"], (0, 1, 2, 2), strict=True):
            b, factors = rows[row]
            first = tuple(doc["grammar"][factors[j][0]][0] for j in (s, t))
            real = case[first]
            labels.append(real)
            wrong += real != guessed
            # Marks contribute through the shared joint instruction. A free
            # terminal contributes a single empty choice of weight one.
            rest = tuple(tuple(j for j in word
                               if doc["grammar"][j][0] not in ("markP", "markQ", "*"))
                         for word in factors)
            correct[b, real, rest] += 1
            assumed[b, guessed, rest] += 1
            if row in (522, 523):
                assert (real, rest) == (523-row, ((241,), (415,), (3, 1, 1)))
        assert correct == assumed and len(correct) == 4
        sequence[tuple(labels)] += 1
    assert sequence == {(0, 1, 2, 2): 18, (1, 0, 2, 2): 28}
    assert wrong == 56
    print("PASS equal remaining products, incorrect role guesses", wrong, dict(sequence))


if __name__ == "__main__":
    groups = read("matching/revised-plan")["couplings"]
    assert groups == read("matching/offers-plan")["couplings"]
    inspect(groups)
