"""Fourth images through 500, assuming V3 <= 1308. No depth or size inference outside this range.

IDs in the tables start from zero. Comparators and the destinations of a
coordinate permutation start from one in text files. A proof label on the
left of a link stands for its actual test domain, not the name of a solver run.
"""
from collections import Counter, defaultdict
from pathlib import Path
import subprocess
import tempfile

import catalogue
import lowcuts
import subsumption
from check import parse_rows
from covers import image_after, words
from projections import matchings, read, require, sorts
from suffix import outputs

ROOT = Path(__file__).resolve().parent
LIMIT = 500
TOTAL = 188
DIRECT = {f"Cut{j}": j for j in (10, 11, 12, 13, 14, 17)}
SHARED = ('Group382', 'Group433', 'Group375', 'Group417', 'Group416', 'Group446', 'Group357', 'Group436', 'Group365', 'Group416B', 'Group378', 'Group385', 'Group429', 'Group364', 'Group415', 'Group415B')


def records():
    entries = []
    for line in (ROOT/"fourth-cases.txt").read_text(encoding="ascii").splitlines():
        if line.startswith("#"):
            continue
        label, size, third, edges = line.split(" ", 3)
        require(int(label) == len(entries) and 0 <= int(third) < 130 and
                0 < int(size) <= LIMIT, "invalid fourth case")
        entries.append((int(size), int(third), tuple(parse_rows([edges], 18, 1)[0])))
    require(len(entries) == TOTAL, "wrong number of fourth cases")
    return entries


def prefixes():
    base = subsumption.prefixes()
    return [base[i]+(row,) for _, i, row in records()]


def controls():
    """Check deletion recursion against every matching on three smaller widths."""
    for n in (4, 6, 8):
        s = outputs(n, read(n)[:3])
        all_images = {q: image_after(s, q) for q in matchings(range(n))}
        for bound in sorted({len(y) for y in all_images.values()}):
            needed = {q: y for q, y in all_images.items() if len(y) <= bound}
            full = {q: len(y) for q, y in needed.items() if len(q) == n//2}
            require(dict(lowcuts.variants(s, full, bound)) == needed, "deletion control")
    print("Every fourth matching at widths 4, 6 and 8 agrees with direct simulation.", flush=True)


def signature(X):
    """Only a bucket. Every match is checked by a full bijection."""
    hist = [[0]*19 for _ in range(18)]
    for x in X:
        w = x.bit_count()
        while x:
            a = x & -x
            hist[a.bit_length()-1][w] += 1
            x -= a
    return tuple(sorted(map(tuple, hist)))


def links(sets, expected=None):
    known = lowcuts.targets()
    tests = {"Compact" if tag == "compact18" else tag: image
             for tag, image in known.items() if tag != "Cut9"}
    tests.update((name, sets[k]) for name, k in DIRECT.items())
    for tag in ("ProductA", "ProductB", "ProductC", *SHARED):
        tests[tag] = words(tag, 18)
    relation = set()
    direct = defaultdict(set)
    for line in (ROOT/"proofs/fourth-links.txt").read_text(encoding="ascii").splitlines():
        a, *rest = line.split()
        b, flip, *dest = map(int, rest)
        require(0 <= b < TOTAL, "invalid destination")
        if a.isdecimal():
            i = int(a)
            require(0 <= i < TOTAL and len(sets[i]) < len(sets[b]) and
                    (i, b) not in relation, "bad proper inclusion")
            src = sets[i]
            relation.add((i, b))
        else:
            require(a in tests and a not in direct[b], "unregistered or repeated test")
            src = tests[a]
            direct[b].add(a)
        require(catalogue.relabel(src, [x-1 for x in dest], flip) <= sets[b],
                "invalid fourth-layer inclusion")
    if expected is not None:
        require(relation == set(expected), "missing or spurious proper inclusion")
    return relation, direct


def frontier(sets, expected=None):
    relation, direct = links(sets, expected)
    labels = set(range(TOTAL))
    minimal = labels - {j for _, j in relation}
    require(all((a, d) in relation for a, b in relation for c, d in relation if b == c),
            "nontransitive strict inclusion list")
    blocked = set(direct) | {b for a, b in relation if a in direct}
    unresolved = minimal - blocked
    require((len(relation), len(minimal), len(blocked), len(unresolved)) == (47, 148, 163, 23),
            "wrong frontier")
    # Only inclusion-minimal unblocked cases need a search. A larger image
    # may still be undecided. The status 'covered' refers to this implication.
    lines = ["# id words status proof-tests proper-subclasses"]
    for k, y in enumerate(sets):
        status = "excluded" if k in blocked else "open" if k in minimal else "covered"
        proof = ",".join(sorted(direct.get(k, ()))) or "-"
        pred = ",".join(map(str, sorted(a for a, b in relation if b == k))) or "-"
        lines.append(f"{k} {len(y)} {status} {proof} {pred}")
    return "\n".join(lines)+"\n"


def inclusions(sets):
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="include4-", delete=False) as temp:
        binary = Path(temp.name)
    try:
        subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT/"subsumption.cpp"),
                        "-o", str(binary)], check=True)
        subsumption.controls(binary)
        result = subsumption.edges(binary, 18, sets)
    finally:
        binary.unlink(missing_ok=True)
    require(sum(len(s) < len(t) for s in sets for t in sets) == 16642, "pair count")
    require(frontier(sets, result) == (ROOT/"fourth-frontier.txt").read_text(encoding="ascii"),
            "fourth-layer frontier differs")
    print("16,642 pairs, 47 proper inclusions, 148 minimal classes, 23 still open.", flush=True)


def witnesses():
    q = prefixes()
    lines = (ROOT/"networks/fourth-tails.txt").read_text(encoding="ascii").splitlines()
    require(len(lines) == TOTAL, "missing seven-layer endings")
    for k, line in enumerate(lines):
        label, *rows = line.split("|")
        tail = tuple(tuple(r) for r in parse_rows(rows, 18, 7))
        require(int(label) == k and sorts(18, q[k]+tail), "failed upper witness")
    print("All 188 fourth-layer representatives have a checked seven-layer ending.", flush=True)


class Census:
    """Check the partition by equality of images up to permutation and complementation."""
    def __init__(self, domains, equivalent):
        self.equivalent = equivalent
        self.sets = []
        self.buckets = defaultdict(list)
        self.hits = Counter()
        self.sizes = Counter()
        self.representatives = {}
        for i, (size, k, q) in enumerate(records()):
            image = image_after(domains[k], q)
            require(len(image) == size, "wrong fourth-layer representative")
            self.sets.append(image)
            self.representatives[k, q] = i
            for flip in (0, 1):
                z = {x ^ (flip * catalogue.ALL) for x in image}
                self.buckets[signature(z)].append((i, z))

    def collect(self, k, domain, hits):
        for row, image in lowcuts.variants(domain, hits, LIMIT):
            matches = {i for i, other in self.buckets[signature(image)]
                       if self.equivalent(18, image, other) is not None}
            require(len(matches) == 1, "fourth-layer classes overlap or miss a case")
            i, = matches
            require(self.representatives.pop((k, row), i) == i, "wrong matching label")
            self.hits[i] += 1
            self.sizes[len(row)] += 1

    def finish(self):
        require(len(self.hits) == TOTAL and not self.representatives, "unseen fourth case")
        require(sum(self.sizes.values()) == 1734, "unexpected matching count")
        print("Fourth matchings by number of gates:", dict(self.sizes), flush=True)
        inclusions(self.sets)
        witnesses()
