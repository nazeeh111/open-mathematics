"""Rebuild the nine-wire centres and verify all route and loss certificates."""
import lzma
import os
from collections import Counter
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[1]/"encounters"
sys.path.insert(0, str(ORIGINAL))
from centres import decode, require
from diagrams import openings
from support import read
import attain
import checkloss
import formula
import profiles


def compile_program(source, binary):
    subprocess.run([os.getenv("CXX", "c++"), "-std=c++17", "-O3",
                    source, "-o", binary], check=True)


def centres(work):
    starts = "".join(a+"\n" for a, _ in openings(9)).encode("ascii")
    enumerations = []
    for method in ("encounters", "audit"):
        binary = work/method
        compile_program(ORIGINAL/(method+".cpp"), binary)
        output = subprocess.check_output([binary, "nine"], input=starts)
        enumerations.append(read(output.decode("ascii").splitlines()))
    data, other = enumerations
    require(len(data) == 300 and data == other, "nine-wire enumerations differ")
    words = [a+b for a, (suffixes, _) in data.items() for b in sorted(suffixes)]
    require(len(words) == len(set(words)) == 7836, "active count")
    for word in words:
        require(len(word) == 63, "wrong depth")
    print("Openings and active circuits", len(data), len(words), flush=True)
    return words


def records(text, count):
    ledger = [{} for _ in range(count)]
    for line in text.splitlines():
        head, right = line.split("/")
        identifier, *entries = head.split()
        k = int(identifier)
        group = tuple(entries)
        require(0 <= k < count and group and group not in ledger[k], "duplicate or invalid group")
        ledger[k][group] = tuple(map(int, right.split()))
    return ledger


def audit(codes, raw):
    data = records(raw.decode("ascii"), len(codes))
    n = steps = trials = rows_with_groups = 0
    stats = Counter()
    for i, code in enumerate(codes):
        rows = decode(code, 9)
        menu, singles = profiles.menus(rows)
        n += singles
        steps += len(menu)
        groups = list(profiles.packs(menu))
        require(len(groups) == len(data[i]) and set(groups) == set(data[i]), "packing coverage")
        if groups:
            rows_with_groups += 1
            signals = checkloss.prepare(rows)
            for group in groups:
                stats[len(group)] += 1
                tests = checkloss.blocked(signals, group, data[i][group])
                trials += len(tests)
                require(checkloss.impossible(menu, group, tests), "uncovered assignment")
        if (i+1) % 1000 == 0:
            print("Verified", i+1, "centres", flush=True)
    print("Single paths, group options, centres with packings", n, steps, rows_with_groups)
    print("Packings", sorted(stats.items()), "loss witnesses", trials, flush=True)
    require(n == 1058500 and steps == 104764 and
            rows_with_groups == 128 and trials == 15246 and
            stats == {6: 56, 7: 1402, 8: 978, 9: 1330}, "unexpected totals")


def main():
    formula.controls()
    attain.verify()
    raw = lzma.decompress((HERE/"losses.xz").read_bytes())
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        codes = centres(work)
        binary = work/"produce"
        compile_program(HERE/"produce.cpp", binary)
        encoded = "".join(x+"\n" for x in codes).encode("ascii")
        regen = subprocess.check_output([binary], input=encoded)
        require(regen == raw, "generation mismatch")
        print("Certificates reproduced", len(raw), "bytes", flush=True)
        audit(codes, raw)
    print("Excluded nine independent inputs through layer three with a perfect first row.")


if __name__ == "__main__":
    main()
