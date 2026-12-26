#!/usr/bin/env python3
"""Cross-check the stream selection by deletion of vertices, at small orders."""
from itertools import combinations
from pathlib import Path
import subprocess
import sys
import tempfile
from repair import data, witness, verify


def separated(rings, cut):
    # Remove the four sites. Find a connected component by ordinary
    # vertex search, independent of the pair-of-links test.
    outside = set(range(len(rings))) - cut
    seed = min(outside)
    reached = {seed}
    pending = [seed]
    while pending:
        for y in rings[pending.pop()]:
            if y in outside and y not in reached:
                reached.add(y)
                pending.append(y)
    return 2 <= len(reached) <= len(outside) - 2


def inspect(word):
    rings = [set(ord(x) - 97 for x in row) for row in word.split(",")]
    valid = set(range(len(rings)))
    for choice in combinations(range(len(rings)), 4):
        block = set(choice)
        if all(len(rings[x] & block) == 2 for x in block) and separated(rings, block):
            valid &= block
    return (len(rings) >= 8 and len(valid) == len(rings),
            {x for x in valid if len(rings[x]) >= 5})


def controls():
    word = "bcdef,afghc,abhid,acijke,adklf,aelgb,bflmh,bgmic,chmjd,dimlk,djle,ekjmgf,gljih"
    masks = [1012, 4726, 4790, 4852, 4980, 6188, 6282, 6312]
    assert verify(word, 18, 7, masks)
    assert verify(word, 18, 7, []) is None
    inst = data(word, 18, 7)
    for wrong in (0, 1, masks[0] | (1 << 10), (1 << 13) - 1):
        try:
            witness(inst, 18, wrong)
        except ValueError:
            continue
        raise AssertionError("invalid certificate accepted")
    print("incomplete and corrupted repairs rejected")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    controls()
    generator = sys.argv[1] if len(sys.argv) > 1 else "plantri"
    here = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as td:
        scan = Path(td) / "scan"
        subprocess.run(["c++", "-std=c++20", "-O3", str(here / "scan.cpp"),
                        "-o", str(scan)], check=True)
        for n in range(6, 15):
            source = subprocess.check_output([generator, "-c4", str(n)])
            result = subprocess.run([str(scan), str(n)], input=source,
                                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
            original = subprocess.check_output([generator, "-c4a", str(n)]).decode().splitlines()
            chosen = []
            total = 0
            for row in original:
                size, word = row.split()
                assert int(size) == n
                selected, apices = inspect(word)
                if selected:
                    chosen.append("F " + word)
                total += len(apices)
            fields = result.stderr.decode().split()
            assert len(original) == int(fields[2]) and int(fields[6]) == total
            assert result.stdout.decode().splitlines() == chosen
            print(n, len(original), len(chosen), total)


if __name__ == "__main__":
    main()
