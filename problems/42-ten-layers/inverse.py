"""Recover the exact three-layer image list through 1,308 words.

Start at the reduced diagrams from catalogue.py. When a second-layer
comparison is removed, try either order of its former outputs and check
the two-layer inclusion. Removing a first-layer comparison always gives
inclusion, since its matching has simply lost one constraint.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from itertools import product
import subprocess
import tempfile

from catalogue import ALL, LIMIT, entries, relabel
from compact import equivalent
from covers import image_after
from filters import network, representatives
from projections import matchings, require
from suffix import outputs

ROOT = Path(__file__).resolve().parent


def collect():
    groups = defaultdict(list)
    for i, _, row, _, _, _ in entries():
        groups[i].append(row)
    return groups


def scan(binary, n, limit, groups):
    """Return all survivors with one removal. The engine rejects a second one."""
    keys = representatives(n)[1]
    data = []
    for i, rows in sorted(groups.items()):
        data.append(f"{n} {limit} {i}")
        for r in network(keys[i-1]):
            data.append(" ".join(map(str, (len(r), *sum(r, ())))))
        data.append(str(len(rows)))
        for r in rows:
            data.append(" ".join(map(str, (len(r), *sum(r, ())))))
    result = subprocess.check_output([str(binary)], input="\n".join(data)+"\n", text=True)
    remaining = set(groups)
    got = {}
    for line in result.splitlines():
        if line.startswith("done "):
            i, size = map(int, line.split()[1:])
            require(i in remaining and len(groups[i]) == size, "missing row")
            remaining.remove(i)
        else:
            i, j, a, b, c, size = map(int, line.split())
            key = i, j, a, b, c
            require(i in remaining and 0 <= j < len(groups[i]) and
                    key not in got and a.bit_count()+b.bit_count() == 1 and c in (0, b),
                    "invalid omission record")
            got[key] = size
    require(not remaining, "unfinished coverage")
    return got


@lru_cache(maxsize=80)
def source(n, i, a, b, c):
    first, second = network(representatives(n)[1][i-1])
    require(a < (1 << len(first)) and b < (1 << len(second)), "omission mask")
    one = tuple(e for t, e in enumerate(first) if not a >> t & 1)
    two = tuple(e for t, e in enumerate(second) if not b >> t & 1)
    words = outputs(n, (one, two))
    for t, (u, v) in enumerate(second):
        if c >> t & 1:
            z = 1 << u | 1 << v
            words = {x ^ z if (x >> u ^ x >> v) & 1 else x for x in words}
    return words


def reverse(n, groups, key):
    i, j, a, b, c = key
    return image_after(source(n, i, a, b, c), groups[i][j])


def controls(binary):
    # Arbitrary triples of matchings, including idles. The thresholds
    # ensure that a prefix at the minimum has no independent omissions.
    n, limit = 6, 11
    rows = list(matchings(tuple(range(n))))
    keys = representatives(n)[1]
    groups = {i: rows for i in range(1, len(keys)+1)}
    require(not scan(binary, n, limit, groups), "unexpected small omission")
    samples = set()
    for key in keys:
        start = outputs(n, network(key))
        for row in rows:
            x = image_after(start, row)
            if len(x) <= limit:
                samples.add(frozenset(x))
    require(samples, "missing control image")
    tested = low = 0
    for r, s in product(rows, repeat=2):
        x = outputs(n, (r, s))
        for t in rows:
            tested += 1
            y = image_after(x, t)
            if len(y) <= limit:
                low += 1
                require(any(equivalent(n, y, z) or equivalent(n, y, {x ^ 63 for x in z})
                            for z in samples), "missing small image")
    print("Six wires:", tested, "triples,", low, "at the minimum", flush=True)


def signature(words):
    columns = [[0]*19 for _ in range(18)]
    for x in words:
        w = x.bit_count()
        while x:
            columns[(x & -x).bit_length()-1][w] += 1
            x &= x-1
    return tuple(sorted(map(tuple, columns)))


def distinguish(domains):
    """Different signatures prove inequivalence. Resolve collisions exactly."""
    buckets = defaultdict(list)
    for label, words in domains.items():
        sig = min(signature(words), signature({x ^ ALL for x in words}))
        for old in buckets[sig]:
            require(equivalent(18, domains[old], words) is None and
                    equivalent(18, domains[old], {x ^ ALL for x in words}) is None,
                    "duplicate equivalence class")
        buckets[sig].append(label)
    require(Counter(map(len, buckets.values())) == {1: 128, 2: 1},
            "wrong signature multiplicities")
    print("130 distinct classes under permutations and complementation.", flush=True)


def audit(domains):
    groups = collect()
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="inverse-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"inverse.cpp"),
                        "-o", str(binary)], check=True)
        controls(binary)
        actual = scan(binary, 18, LIMIT, groups)
    finally:
        binary.unlink(missing_ok=True)
    require(len(actual) == 78 and sum(bool(a) for _, _, a, _, _ in actual) == 66,
            "wrong unreduced counts")
    for line in (ROOT/"proofs/omissions.txt").read_text(encoding="ascii").splitlines():
        i, j, a, b, c, label, flip, *p = map(int, line.split())
        key = i, j, a, b, c
        size = actual.pop(key)
        words = reverse(18, groups, key)
        require(len(words) == size and relabel(words, [x-1 for x in p], flip) == domains[label],
                "incorrect omission map")
    require(not actual, "missing omission map")
    distinguish(domains)
    print("Verified all 66 first-layer and 12 second-layer extra entries.", flush=True)
