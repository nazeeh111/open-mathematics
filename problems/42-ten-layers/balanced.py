"""The 8+9 product and restrictions within every independent 9-wire part."""
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from componentcuts import rebuild
from components import shape
from covers import instance as word_instance, words
from products import enumerate_cases, orders
from slices import connected
from projections import matchings, require, sorts
from suffix import outputs
from transfer import network

ROOT = Path(__file__).resolve().parent
EIGHT = {0, 128, 144, 192, 208, 212, 224, 240, 244, 246, 248, 252, 254, 255}
NINE = {0, 256, 272, 320, 336, 352, 368, 376, 384, 400, 448, 452, 464,
        468, 480, 484, 486, 496, 500, 502, 503, 504, 508, 510, 511}
SMALL = {x << 1 for x in EIGHT} | {511}
TEST = NINE - {376, 486, 503}
CASES = {"Short350": 17, "Slice308": 17}


def reverse(n, X):
    return {((1 << n)-1) ^ int(f"{x:0{n}b}"[::-1], 2) for x in X}


def combine(k, A, B):
    return {x | y << k for x in A for y in B}


def instance(name):
    return word_instance(name, CASES[name])


def fits(n, source, target, reflect=True):
    """Send a chain in target to the sorted chain and compare the other words."""
    base = shape(n, "")
    require(base <= source, "missing source chain")
    tests = [source - base]
    if reflect:
        tests.append(reverse(n, source) - base)
    for path in orders(n, target):
        for extra in tests:
            if all(sum(1 << path[i] for i in range(n) if x >> i & 1) in target
                   for x in extra):
                return True
    return False


def controls():
    chain = {0, 4, 6, 7}
    require(not fits(3, chain, chain - {7}), "missing all-one endpoint")
    require(not fits(3, chain, chain - {0}), "missing all-zero endpoint")
    require(fits(3, chain, chain), "complete chain")
    for n in (3, 4):
        targets = [outputs(n, (m,)) for m in matchings(range(n))]
        for source in targets:
            seen = set()
            for t in (source, reverse(n, source)):
                for order in permutations(range(n)):
                    seen.add(frozenset(sum(((x >> i) & 1) << j
                                           for i, j in enumerate(order)) for x in t))
            for target in targets:
                require(fits(n, source, target) == any(y <= target for y in seen),
                        "chain test disagrees with permutations")


def factors(binary):
    all_sets = {}
    for n, m, base in ((8, 17, EIGHT), (9, 3240, NINE)):
        groups = rebuild(binary, n, 4)
        require(len(groups) == m and min(map(len, groups)) == len(base), "size of cover")
        least = [x for x in groups if len(x) == len(base)]
        require(len(least) == 1 and fits(n, base, least[0]), "unexpected minimum")
        all_sets[n] = groups
    require(reverse(8, EIGHT) == EIGHT, "wrong symmetry on eight")
    for target in all_sets[9]:
        for pattern in (SMALL, reverse(9, SMALL)):
            require(fits(9, pattern, target, reflect=False), "missing eight-wire slice")
    print("Both pin values verified on all 3240 reduced nine-wire images.", flush=True)
    return all_sets


def audit_cover():
    controls()
    storage = ROOT/".build"
    storage.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=storage, prefix="balanced-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"shortprefix.cpp"),
                        "-o", str(binary)], check=True)
        return factors(binary)
    finally:
        binary.unlink(missing_ok=True)


def witnesses():
    require(words("Short350", 17) == combine(8, EIGHT, NINE), "wrong product")
    P = network("Small89", 17, 11)
    require(sorts(17, P), "8+9 upper witness")
    for n, shift, local in ((8, 0, EIGHT), (9, 8, NINE)):
        q = [tuple((i-shift, j-shift) for i, j in row if shift <= i < shift+n)
             for row in P[:4]]
        x = outputs(n, q)
        require(len(x) == len(local) and fits(n, local, x), "factor mismatch")
    require(all(not (i < 8 <= j) for row in P[:4] for i, j in row), "factor crossing")
    full = outputs(17, P[:4])
    require(len(full) == 350, "wrong product size")
    alt = network("other17", 17, 10)
    require(len(outputs(17, alt[:4])) == 350 and sorts(17, alt), "other 350-word example")
    big = network("Small99", 18, 11)
    require(sorts(18, big) and len(outputs(18, big[:4])) == 625, "balanced minimum")
    require(all(not (i < 9 <= j) for row in big[:4] for i, j in row), "mixed factors")
    print("Two 350-word openings have witnesses at depths eleven and ten.", flush=True)



def transform(source, flag, path):
    require(flag in (0, 1) and sorted(path) == list(range(len(path))), "invalid permutation")
    return {sum((((x >> k) & 1) ^ flag) << j for k, j in enumerate(path)) for x in source}


def nine_maps(groups):
    targets = groups[9]
    used = set()
    for row in (ROOT/"proofs/Slice9.txt").read_text().splitlines():
        i, flag, *path = map(int, row.split())
        require(0 <= i < len(targets) and i not in used and len(path) == 9, "nine-wire map")
        require(transform(TEST, flag, path) <= targets[i], "missing test in nine")
        used.add(i)
    require(len(used) == 2283, "wrong number of covered factors")
    require(min(len(x) for x in groups[8] if not fits(8, EIGHT, x)) >= 17, "other eight")
    print("Checked nine-wire containments", len(used), flush=True)


def ten_maps(images):
    targets = sorted((tuple(sorted(x)) for x in images), key=lambda x: (len(x), x))
    require(len(targets) == 116 and len(targets[-1]) == 36, "wrong ten-wire image list")
    used = set()
    for row in (ROOT/"proofs/Slice10.txt").read_text().splitlines():
        i, site, bit, flag, *path = map(int, row.split())
        require(0 <= i < len(targets) and i not in used and len(path) == 9, "ten-wire map")
        require(0 <= site < 10 and bit in (0, 1), "bad pin")
        Y = {(x & ((1 << site)-1)) | ((x >> (site+1)) << site)
             for x in targets[i] if (x >> site) & 1 == bit}
        require(transform(TEST, flag, path) <= Y, "missing test after pin")
        used.add(i)
    require(len(used) == len(targets), "some factors not checked")
    print("Ten-wire images through 36 words all admit a 22-word restriction.", flush=True)


def cover10():
    storage = ROOT/".build"
    storage.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=storage, prefix="pins-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"products.cpp"),
                        "-o", str(binary)], check=True)
        ten_maps(enumerate_cases(binary, 10, 36))
    finally:
        binary.unlink(missing_ok=True)


def low_test():
    require(TEST < NINE and len(TEST) == 22, "nine-wire test")
    X = combine(8, EIGHT, TEST)
    require(words("Slice308", 17) == X and connected(X, 17), "wrong product or levels")

def audit():
    groups = audit_cover()
    witnesses()
    low_test()
    nine_maps(groups)
    cover10()


if __name__ == "__main__":
    audit()
