"""Compare both projections when one has V3=800 and V4=352."""
from collections import Counter
from pathlib import Path

from check import parse_rows
from coupling import orbit17
from covers import image_after, words
from projections import free, require
from suffix import outputs
from third import enumerate_rows
from transfer import cube, network

ROOT = Path(__file__).resolve().parent
SIZES = {"MateA17": 340, "Opp417": 393, "Opp517": 393, "Direct17": 352}


def transpose(x, i, j):
    if (x >> i ^ x >> j) & 1:
        return x ^ (1 << i) ^ (1 << j)
    return x


def images():
    start = outputs(17, cube())
    representatives = set()
    seen = Counter()
    for line in (ROOT/"proofs/mates.txt").read_text(encoding="ascii").splitlines():
        name, flip, *items = line.split()
        p = tuple(int(z)-1 for z in items[:17])
        require(flip in ("0", "1") and sorted(p) == list(range(17)), "bad projection map")
        row = tuple(parse_rows([" ".join(items[17:])], 17, 1)[0])
        require(len(row) == 8 and len(image_after(start, row)) == 352, "bad projection")
        h, = free(row, 17)
        require(h in (7, 15), "idle position is not a cube maximum")
        require(min(len(image_after(start, row[:j]+row[j+1:])) for j in range(8)) == 354,
                "missing submatching")
        orbit = orbit17(row)
        require(not orbit & representatives and len(orbit) == 36, "wrong orbit")
        representatives.update(orbit)
        core = tuple(e for e in row if 16 not in e)
        loose = image_after(start, core)
        full = image_after(loose, ((h, 16),))
        require((len(loose), len(full)) == (408, 393), "unexpected second projection")
        require({transpose(x, h, 16) for x in full} <= loose, "omitted comparison")
        tests = words(name)
        require(len(tests) == SIZES[name], "wrong test size")
        other = ((1 << 17)-1)*int(flip)
        moved = {sum((x >> i & 1) << j for i, j in enumerate(p)) ^ other for x in tests}
        target = image_after(start, row) if name == "Direct17" else full
        require(moved <= target, "test does not embed")
        if name == "Direct17":
            opposite = network("opposite393", 17, 10)
            require(outputs(17, opposite[:4]) == full, "wrong positive opposite")
            other = network("opening352", 17, 10)
            require(len(outputs(17, other[:3])) == 800 and
                    len(outputs(17, other[:4])) == 352, "wrong positive example")
        seen[name] += 1
    require(seen == {"MateA17": 4, "Opp417": 1, "Opp517": 1, "Direct17": 1}, "missing representative")
    return representatives


def audit(process):
    expected = images()
    first = orbit17(tuple((i, i+8) for i in range(8)))
    second = orbit17(network("other17", 17, 10)[3])
    _, actual = enumerate_rows(process, 17, outputs(17, cube()), 353)
    targets = {row: size for group, size in ((first, 336), (second, 350), (expected, 352))
               for row in group}
    require(len(targets) == 6+36+252 and actual == targets, "fourth matching counts")
    print("Seven further orbits at 352, giving 252 fourth matchings. "
          "Six opposite tests and one direct test cover all seven.", flush=True)
