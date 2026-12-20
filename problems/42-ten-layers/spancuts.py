"""Ten-wire factors through 37 words, including the thirteen exceptional images."""
from collections import Counter
from pathlib import Path
import subprocess
import tempfile

from balanced import EIGHT, TEST, combine, transform
from check import read_network
from products import enumerate_cases
from projections import require
from suffix import instance as suffix, outputs


ROOT = Path(__file__).resolve().parent
CASES = ("Span118",)


def prefix():
    return read_network(ROOT/"networks/Span118.txt", 18, 4)


def instance(name):
    require(name == "Span118", "unknown product test")
    return suffix(18, prefix(), 10)


def special():
    q = prefix()
    require(all(not (i < 8 <= j) for row in q for i, j in row), "crossing")
    full = outputs(18, q)
    right = {x >> 8 for x in full}
    require(len(right) == 37 and full == combine(8, EIGHT, right), "wrong factor")
    return right


def maps(targets, size, choices):
    count = Counter()
    sites = set()
    for line in (ROOT/f"proofs/Sites{size}.txt").read_text().splitlines():
        i, site, code, flag, *path = map(int, line.split())
        require(0 <= i < len(targets) and i not in sites and len(targets[i]) == size,
                "wrong target")
        sites.add(i)
        original = set(targets[i])
        if site == -1:
            require(code in choices and len(path) == 10, "bad full test")
            require(transform(choices[code], flag, path) <= original, "missing full test")
            count[code] += 1
        else:
            require(0 <= site < 10 and code in (0, 1) and len(path) == 9, "bad pin")
            cut = {(x & ((1 << site)-1)) | ((x >> (site+1)) << site)
                   for x in original if (x >> site) & 1 == code}
            require(transform(TEST, flag, path) <= cut, "missing nine-wire test")
            count[0] += 1
    require(sites == {i for i, t in enumerate(targets) if len(t) == size}, "uncovered image")
    print("Maps at", size, "words", sorted(count.items()), flush=True)
    return count


def catalogue(limit):
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="ten-", delete=False) as tmp:
        binary = Path(tmp.name)
    try:
        subprocess.run(["c++", "-O3", "-std=c++17", str(ROOT/"products.cpp"),
                        "-o", str(binary)], check=True)
        images = enumerate_cases(binary, 10, limit)
        return sorted((tuple(sorted(x)) for x in images), key=lambda t: (len(t), t))
    finally:
        binary.unlink(missing_ok=True)


def audit():
    targets = catalogue(37)
    require(len(targets) == 495 and len(targets[115]) == 36, "ten-wire census")
    require(maps(targets, 37, {118: special()}) == {0: 366, 118: 13}, "coverage")


if __name__ == "__main__":
    audit()
