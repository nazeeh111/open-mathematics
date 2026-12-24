"""Replay the two independent-input restrictions on eighteen wires."""
from collections import Counter
from pathlib import Path
import lzma
import os
import subprocess
import sys
import tempfile

import contacts
import independent
from basis import decode, openings, require
from tests import controls
from witness import witness


ROOT = Path(__file__).resolve().parent
SIZES = {"core": (178, 403121, 150684, 761), "pair": (5576, 83474, 35500, 3744),
         "ordered": (12192, 1564280, 722072, 0)}


def check_forest(work, name, cases):
    require(len(cases) == len(set(cases)) == SIZES[name][0], "case count")
    spec = work/(name+".txt")
    spec.write_text("".join(" ".join(map(str, row))+"\n" for row in cases), encoding="ascii")
    data = lzma.decompress((ROOT/"proofs"/(name+".xz")).read_bytes())
    require(len(data) == 2*SIZES[name][1], "proof size")
    regenerated = subprocess.check_output([work/"generate", spec])
    require(data == regenerated, "different regenerated certificate")
    result = subprocess.run([work/"verify", spec], input=data, capture_output=True, check=True)
    if name == "core":
        for broken in (b"", b"\0", b"\0\0", b"\xff\xff", b"\0\1",
                       data[:-1], data+b"\0\0"):
            check = subprocess.run([work/"verify", spec], input=broken, capture_output=True)
            require(check.returncode == 1 and b"invalid case or certificate" in check.stderr,
                    "bad response to corruption test")
    counts = tuple(map(int, result.stderr.split()))
    require(counts == SIZES[name], "verification counts")
    leaves = []
    for line in result.stdout.decode("ascii").splitlines():
        index, code = line.split()
        j = int(index)
        require(0 <= j < len(cases) and len(code) == 6*(8+sum(cases[j][1:3])), "leaf format")
        leaves.append((j, code))
    require(len(set(leaves)) == len(leaves) == counts[-1], "leaves")
    print(name, "roots, nodes, dead ends, positive leaves", *counts, flush=True)
    return leaves


def main():
    controls()
    witness()
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        for name in ("generate", "verify"):
            subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-O3",
                            ROOT/(name+".cpp"), "-o", work/name], check=True)
        choices = openings()
        eight = check_forest(work, "core", choices)
        cores = sorted((code, 0, 0) for _, code in eight)
        require(len(cores) == len(set(cores)), "duplicate cores")
        sizes = Counter(sum(map(len, decode(code, 8))) for code, _, _ in cores)
        require(sizes == {19: 58, 20: 134, 21: 291, 22: 188, 23: 89, 24: 1}, "gate counts")
        print("All eight-wire sizes", sorted(sizes.items()), flush=True)
        counts = Counter()

        def cross(case):
            entries = contacts.routes(case)
            require(entries == independent.recompute(case), "inconsistent contact sets")
            counts[len(case[0])//6] += len(entries)
            return entries

        pairs = contacts.pairs((c, cross(c)) for c in cores)
        require(counts[8] == 1432, "eight-wire paths")
        paired = check_forest(work, "pair", pairs)
        require(len({j for j, _ in paired}) == 1564, "paired cases")

        def expand():
            for j, code in sorted(paired):
                base = pairs[j]
                entries = cross((code, *base[1:]))
                require(contacts.pack(entries) == independent.multisets(entries),
                        "inconsistent packings")
                yield base, entries

        last, hist, groups = contacts.last(expand())
        require(counts[10] == 49480 and hist == {0: 1800, 2: 848, 4: 856, 6: 240}
                and groups == 3640, "ten-wire paths")
        print("Independent route checks", sorted(counts.items()), flush=True)
        require(not check_forest(work, "ordered", last), "a final case remains")
    print("Verified the restriction on the first four layers. The exact depth is open.")


if __name__ == "__main__":
    require(sys.argv[1:] in ([], ["--four"]), "usage: replay.py [--four]")
    main()
    if not sys.argv[1:]:
        subprocess.run([sys.executable, "-B", ROOT/"third/replay.py"], check=True)
