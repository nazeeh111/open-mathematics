"""Audit direct word-set inclusions and complete families of upper witnesses.

Each mapping row gives a fourth matching, an obstruction, a possible extra
constant bit, a flag for complementing all bits, and the target wire for
each source wire. All wire labels in the data files are one-based.
"""
from functools import lru_cache
from pathlib import Path

from check import parse_rows
from covers import image_after, words
from projections import require, sorts
from suffix import CASES, case, outputs

ROOT = Path(__file__).resolve().parent


@lru_cache(None)
def obstruction(name, n):
    if name in CASES:
        m, prefix, d = case(name)
        require(m == n and d-len(prefix) == 6, "wrong suffix depth or width")
        return outputs(m, prefix)
    return words(name, n)


def mappings(label, names, states, pinned_pair=None):
    """Read the explicit coordinate maps. Validate every word in every inclusion."""
    result = set()
    for record in (ROOT/f"proofs/{label}-map.txt").read_text().splitlines():
        desc, data = record.split("|")
        row = tuple(sorted(parse_rows([desc], 18, 1)[0]))
        name, extra, dual, *dest = data.split()
        require(name in names and extra in ("-", "0", "1") and dual in ("0", "1"),
                "invalid obstruction")
        n = names[name]
        require(n + int(extra != "-") == 18, "wrong embedding width")
        p = [int(i)-1 for i in dest]
        require(sorted(p) == list(range(18)), "not a permutation")
        source = states
        # A list may use both full tests and endpoint projections.
        # Only a 17-wire test adjoins a constant, as checked above.
        if pinned_pair is not None and n == 17:
            value = int(extra) ^ int(dual)
            wire = pinned_pair[value]  # fix the lower position to 0 or the upper to 1
            source = {x for x in states if (x >> wire & 1) == value}
            require(len(source) == 800, "wrong pinned domain")
        target = image_after(source, row)
        shift = int(extra == "1") << 17
        flip = int(dual)*((1 << 18)-1)
        for word in obstruction(name, n):
            z = word | shift
            y = sum((z >> i & 1) << j for i, j in enumerate(p)) ^ flip
            require(y in target, f"test {word} missing in {desc}")
        require(row not in result, "duplicate mapping")
        result.add(row)
    return result


def witnesses(label, stem, wanted):
    """Eight matchings per line, separated by |. Check all binary inputs."""
    result = set()
    path = ROOT/f"networks/{label}.txt"
    for record in path.read_text().splitlines():
        layers = tuple(tuple(sorted(r)) for r in parse_rows(record.split("|"), 18, 8))
        require(layers[0] not in result, "duplicate upper witness")
        require(sorts(18, stem + layers), f"unsorted input in {label} row {len(result)+1}")
        result.add(layers[0])
    require(result == wanted, f"incomplete upper witnesses for {label}")
