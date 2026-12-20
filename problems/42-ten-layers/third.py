"""Minimum image sizes after three arbitrary layers, using matching.cpp.

The default run checks all widths 3..18. One or more widths can be given.
--range FIRST LAST restricts a single width to a 1-based interval of filter
indices. A range run never reports a global conclusion.
"""
import argparse
import lzma
from collections import Counter
from contextlib import contextmanager
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

import cells
import filters
from covers import image_after
from check import parse_rows
from cubes import perfect
from projections import require
from suffix import outputs
from transfer import cube

ROOT = Path(__file__).resolve().parent
MIN = dict(enumerate((4, 5, 9, 11, 19, 20, 40, 55, 80, 100, 180, 220, 380,
                      400, 800, 1100), start=3))
COUNT = dict(enumerate((1, 2, 4, 5, 8, 12, 22, 21, 48, 50, 117, 94, 262,
                        211, 609, 411), start=3))


@contextmanager
def engine():
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="matching-", delete=False) as pending:
        binary = Path(pending.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"matching.cpp"),
                        "-o", str(binary)], check=True)
        with subprocess.Popen([str(binary)], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, text=True) as process:
            try:
                yield process
            finally:
                process.stdin.close()
                require(process.wait() == 0, "matching enumerator failed")
    finally:
        binary.unlink(missing_ok=True)


def enumerate_rows(process, n, states, limit):
    print(n, limit, len(states), *sorted(states), file=process.stdin, flush=True)
    reply = process.stdout.readline()
    require(reply.endswith("\n"), "truncated matching enumeration")
    bound, *parts = reply.split("|")
    result = {}
    for part in parts:
        size, *labels = map(int, part.split())
        require(sorted(labels) == list(range(1, n+1+(n % 2))), "invalid matching")
        row = tuple((a-1, b-1) for a, b in zip(labels[::2], labels[1::2]) if b <= n)
        require(len(row) == n//2 and all(a < b for a, b in row), "bad dummy or edge")
        require(row == tuple(sorted(row)) and row not in result, "repeated matching")
        require(int(bound) <= size <= limit, "incorrect output count")
        # The C++ engine checks ALL reported rows by direct evaluation.
        # Also evaluate small cases, general-purpose uses, and three-layer
        # minimizers in Python. Large auxiliary lists are compared in full.
        if n <= 16 or size <= MIN[n] or limit not in CAPS.values():
            require(len(image_after(states, row)) == size, "image size mismatch")
        result[row] = size
    return int(bound), result


def direct(n, states):
    """Unpruned control on the small widths, including every choice of idle."""
    m = n + n % 2
    result = {}
    for row in perfect(tuple(range(m))):
        real = tuple((i, j) for i, j in row if j < n)
        result[real] = len(image_after(states, real))
    return result


def block_image(n):
    if n == 1:
        return {0, 1}
    if n == 4:
        return {16 - (1 << i) for i in range(5)}
    if n == 6:
        return set(cells.X)
    require(n == 8, "unexpected block")
    return outputs(8, tuple(tuple(e for e in row if e[0] < 8) for row in cube()))


def permute(x, order):
    return sum((x >> i & 1) << j for j, i in enumerate(order))


def factor(n, words):
    """Check the claimed products by projection, permutation and cardinality."""
    columns = [sum(1 << j for j, x in enumerate(words) if x >> i & 1) for i in range(n)]
    unseen, parts = set(range(n)), []
    while unseen:
        component = [unseen.pop()]
        for i in component:
            for j in sorted(unseen):
                if not columns[i] & ~columns[j] or not columns[j] & ~columns[i]:
                    component.append(j)
                    unseen.remove(j)
        parts.append(component)
    require(sorted(map(len, parts)) == {16: [8, 8], 17: [1, 8, 8],
                                       18: [4, 6, 8]}[n], "wrong factor sizes")
    total = 1
    for comp in parts:
        target = block_image(len(comp))
        total *= len(target)
        local = {permute(x, comp) for x in words}
        require(len(local) == len(target), "wrong local size")
        counts = [sum(x >> i & 1 for x in local) for i in range(len(comp))]
        wanted = [sum(x >> i & 1 for x in target) for i in range(len(comp))]
        require(any([counts[i] for i in p] == wanted and
                    {permute(x, p) for x in local} == target
                    for p in permutations(range(len(comp)))), "wrong local image")
        mask = (1 << len(comp))-1
        require({mask ^ permute(x, reversed(range(len(comp)))) for x in target} == target,
                "reflection changes target")
    require(total == len(words), "not a product")


def audit_deletions(n, states, row):
    """A partial minimizer must extend to one of the enumerated matchings."""
    full = image_after(states, row)
    dispensable = []
    for j, gate in enumerate(row):
        subrow = row[:j] + row[j+1:]
        if len(image_after(states, subrow)) == len(full):
            dispensable.append(gate)
    reduced = tuple(e for e in row if e not in dispensable)
    require(image_after(states, reduced) == full, "image changes at joint deletion")
    # In particular every intermediate omission also gives the same set
    # when all the omitted gates already compare ordered pairs.
    require(all(all((x >> i & 1) <= (x >> j & 1) for x in full)
                for i, j in dispensable), "omitted pair may swap")
    factor(n, full)
    return len(dispensable)


# The larger cutoffs preserve low-cardinality matchings even above
# the minimum for the two joint projection and component checks.
CAPS = {17: 1044, 18: 1308}


def catalogue(n):
    """One-based filter indices. Each following row gives a count and a matching."""
    result = []
    with lzma.open(ROOT/f"proofs/third{n}.txt.xz", "rt") as source:
        for line in source:
            fields = line.split()
            if len(fields) == 1:
                result.append({})
                require(int(fields[0]) == len(result), "wrong catalogue order")
            else:
                size, row = line.strip().split(" ", 1)
                pairs = parse_rows([row], n, 1)[0]
                key = tuple(sorted(pairs))
                require(MIN[n] <= int(size) <= CAPS[n] and len(key) == n//2
                        and key not in result[-1], "invalid listed matching")
                result[-1][key] = int(size)
    require(len(result) == COUNT[n], "truncated catalogue")
    return result


def audit(process, n, interval=None, progress=None):
    keys = filters.representatives(n)[1]
    require(len(keys) == COUNT[n], "incorrect number of filters")
    lo, hi = interval or (1, len(keys))
    require(1 <= lo <= hi <= len(keys), "range outside list")
    result = Counter()
    idles = Counter()
    listed = catalogue(n) if n in CAPS else None
    for index in range(lo, hi+1):
        # Only cache zero contributions. Revisit every minimizing filter to
        # regenerate its full count and check all equality and deletion cases.
        job = f"third-no-minimum-{n}-{index}"
        if progress and progress.done(job):
            continue
        states = outputs(n, filters.network(keys[index-1]))
        threshold = CAPS.get(n, MIN[n]) if n > 10 else 1 << n
        lower, rows = enumerate_rows(process, n, states, threshold)
        if listed is not None:
            require(rows == listed[index-1], f"matching list mismatch at {n}, {index}")
        if n <= 10:
            require(rows == direct(n, states), "unpruned control differs")
        for row, count in rows.items():
            require(count >= MIN[n], f"smaller image at {n}, {index}, {row}")
            if count == MIN[n]:
                result[index] += 1
                if n >= 16:
                    idles[audit_deletions(n, states, row)] += 1
        if progress and index not in result:
            progress.record(job)
        if n >= 15 and (index % 25 == 0 or index == hi):
            print(f"Width {n}, checked filters {lo}..{index} of {len(keys)}", flush=True)
    if interval:
        print("Partial run only.", n, interval, dict(result), dict(idles), flush=True)
        return
    require(result, f"no witness for width {n}")
    if n >= 16:
        records = {16: ({144: 12}, {0: 12}), 17: ({310: 12}, {0: 12}),
                   18: ({55: 2, 244: 6}, {0: 2, 1: 6})}
        require((result, idles) == records[n], "unexpected equality cases")
    print(f"Width {n}, {len(keys)} filters, three-layer minimum {MIN[n]}, "
          f"counts by minimizing filter {dict(result)}, "
          f"dispensable comparisons at widths 16..18 {dict(idles)}", flush=True)


def main(widths=None, interval=None, progress=None):
    with engine() as process:
        for n in widths or range(3, 19):
            audit(process, n, interval, progress)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("widths", nargs="*", type=int)
    parser.add_argument("--range", nargs=2, type=int, metavar=("FIRST", "LAST"))
    parser.add_argument("--resume", action="store_true",
                        help="cache checked non-minimizing filters, shared with replay.py")
    args = parser.parse_args()
    if args.range and len(args.widths) != 1:
        parser.error("supply a single width for a range check")
    if args.resume:
        from proofio import Progress
        main(args.widths, args.range, Progress())
    else:
        main(args.widths, args.range)
