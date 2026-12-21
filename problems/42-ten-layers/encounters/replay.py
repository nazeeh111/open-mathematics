"""Regenerate the small trees and the central restrictions with two enumerators."""
from collections import Counter
from pathlib import Path
import lzma
import os
import subprocess
import sys
import tempfile

import arms
import branch
import centres
import diagrams
import forward
import limit
import positive
import support
from centres import require


HERE = Path(__file__).resolve().parent
CERTS = HERE/"proofs"


def run(exe, *arguments, payload=b""):
    return subprocess.check_output([str(exe), *map(str, arguments)], input=payload)


def small(binary):
    branch.audit(CERTS)
    for n, d in ((3, 2), (4, 2), (5, 4), (6, 4), (7, 5), (8, 5), (9, 6)):
        rebuilt = run(binary, "refute", n, d, n//2)
        require(rebuilt == lzma.decompress((CERTS/f"s{n}.bin.xz").read_bytes()),
                "different branch stream")
    for n, d, active, total in ((3, 3, 6, 6), (4, 4, 84, 348), (5, 5, 2070, 4320),
                               (6, 5, 1800, 7470), (6, 6, 575190, 8976780)):
        a, b, _, _ = map(int, run(binary, "count", n, d, -1).split())
        require((a, b) == (active, total), "different unrestricted count")
        print("Width and depth", n, d, "active and all", a, b, flush=True)


def thirteen(primary, direct):
    for m in (6, 7):
        for k in range(m//2+1):
            left = sorted(run(primary, "list", m, m-1, k).splitlines())
            right = sorted(run(direct, m, k).splitlines())
            require(left == right, "centre list mismatch")
    cases = centres.coverage(primary, 6, 5)
    require(not cases, "possible extension at width 11")
    cases = centres.coverage(primary, 7, 6)
    require(len(cases) == 356, "incidence list mismatch")
    stream = lzma.decompress((CERTS/"side13.xz").read_bytes())
    require(arms.audit(stream, cases) == (8597, 4493), "wrong proof size")
    require(stream == arms.encode(cases), "different regenerated side proofs")


def seventeen(primary, direct):
    keys = "".join(k+"\n" for k, _ in diagrams.openings(9)).encode("ascii")
    first = support.read(run(primary, "nine", payload=keys).decode("ascii").splitlines())
    other = support.read(run(direct, "nine", payload=keys).decode("ascii").splitlines())
    require(len(first) == 300 and first == other, "different active centre lists")
    print("Both enumerations agree on all nine-wire centres", flush=True)
    require(support.populations(first) == (110428920, 615478500), "populations")
    sizes, total, hist = support.audit(first)
    require(sizes == Counter({25: 104, 26: 1820, 27: 4614, 28: 1298}), "size counts")
    require(total == 29848 and hist == Counter({0: 1424, 1: 2778, 2: 2908, 3: 512,
                                                4: 160, 5: 54}), "contact counts")
    n = 0
    for a, (suffixes, _) in first.items():
        for b in sorted(suffixes):
            forward.check(centres.decode(a+b, 9), 9, physical=n % 100 == 0)
            n += 1
    print("Forward check of all deletion masks", n, flush=True)


def verify():
    networks = HERE.parent/"networks"
    positive.controls(networks)
    limit.audit(HERE/"exterior18.txt")
    for label, n, d in (("11", 11, 8), ("13", 13, 9), ("17", 17, 10),
                        ("eldenk17", 17, 10), ("18", 18, 11)):
        subprocess.run([sys.executable, "-B", str(HERE.parent/"check.py"), str(n), str(d),
                        str(networks/(label+".txt"))], check=True)
    with tempfile.TemporaryDirectory(prefix="encounters-") as work:
        paths = []
        for name in ("encounters", "audit", "fibres"):
            dest = Path(work)/name
            subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                            str(HERE/(name+".cpp")), "-o", str(dest)], check=True)
            paths.append(dest)
        small(paths[0])
        thirteen(*paths[:2])
        seventeen(*paths[:2])
        subprocess.run([str(paths[2]), str(HERE.parent/"prefixes.txt")], check=True)
    print("Checked the depth lower bounds at 11, 13 and 17. Width 18 is open here.")


if __name__ == "__main__":
    verify()
