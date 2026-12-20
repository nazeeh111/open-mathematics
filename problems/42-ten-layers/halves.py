"""A cover at the fourth cut for equal parts of size nine."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path

from balanced import EIGHT, NINE, audit_cover, combine, reverse, transform
from components import shape
from projections import require
from slices import connected
import splitchoices

ROOT = Path(__file__).resolve().parent
CASES = ("Pairs20", "Pairs20D", "OtherTwo")
MASKS = (6078, 13151, 13663, 14238, 14298, 15774)
REST = {
    2558: {0, 128, 256, 264, 384, 388, 392, 396, 400, 404, 408, 412, 416,
           432, 436, 444, 448, 452, 456, 460, 468, 476, 480, 484, 488, 492,
           496, 500, 501, 502, 503, 504, 508, 509, 510, 511},
    3088: {0, 8, 128, 136, 256, 264, 384, 388, 392, 396, 400, 404, 408, 412,
           416, 424, 436, 444, 448, 452, 456, 460, 468, 476, 480, 484, 488,
           492, 496, 500, 501, 502, 503, 504, 508, 509, 510, 511},
}


def template(mask):
    base = shape(9, "")
    extras = sorted(NINE - base)
    require(len(extras) == 15 and 0 <= mask < 32768, "nine-wire mask")
    return set(base) | {x for i, x in enumerate(extras) if (mask >> i) & 1}


def domains(name):
    require(name in CASES, "unknown test for equal parts")
    if name == "OtherTwo":
        return 17, [combine(8, EIGHT, Y) for Y in REST.values()]
    tests = []
    for a, b in combinations_with_replacement(MASKS, 2):
        right = template(b)
        if name == "Pairs20D":
            right = reverse(9, right)
        tests.append(combine(9, template(a), right))
    return 18, tests


def instance(name):
    return splitchoices.instance(*domains(name))


def coverage(groups):
    used = set()
    counts = Counter()
    for line in (ROOT/"proofs/Halves.txt").read_text().splitlines():
        i, code, flag, *p = map(int, line.split())
        require(0 <= i < len(groups) and i not in used and len(p) == 9, "bad index")
        if code in MASKS:
            require(i not in REST, "misidentified extra case")
            X = template(code)
            require(len(X) == 20, "wrong number of words")
        else:
            require(code == i and i in REST, "wrong exception")
            X = REST[i]
            require(len(X) == len(groups[i]), "wrong exceptional size")
        require(transform(X, flag, p) <= groups[i], "failed nine-wire map")
        counts[code] += 1
        used.add(i)
    require(len(used) == len(groups) == 3240, "incomplete cover")
    require([counts[k] for k in MASKS] == [43, 308, 6, 3, 24, 2854], "coverage")
    print("All nine-wire factors", sorted(counts.items()), flush=True)


def audit():
    splitchoices.controls()
    coverage(audit_cover()[9])
    for name in CASES:
        n, tests = domains(name)
        sizes = [len(X) for X in tests]
        require(sizes == ([504, 532] if n == 17 else [400]*21), "product sizes")
        require(all(connected(X, n) for X in tests), "disconnected levels")
        print(name, len(tests), "product tests", len(set.union(*tests)), "words", flush=True)


if __name__ == "__main__":
    audit()
