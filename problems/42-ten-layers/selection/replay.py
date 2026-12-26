"""Replay the signal bounds without a SAT solver or network access."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
import lzma
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

import controls
import sixteen
from joint import eliminate
from openings import cases, check, specification
from signals import Opening, histories, read_census, record

HERE = Path(__file__).resolve().parent
# The coverage counts are independently computed from unrestricted
# second matchings, with one representative of the first matching.
COVER = ("13 568504 103768 212\n14 2390480 395128 136\n"
         "15 10349536 1651040 494\n16 46206736 6771344 323\n")
TOTAL = (1856, 2514, 2998, 7502)  # mask pairs, histories, two mixed settings


def compile_programs(work):
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    for name in ("cover", "census", "audit", "pins"):
        subprocess.run([*compiler, "-O3", "-std=c++17", HERE/f"{name}.cpp",
                        "-o", work/name], check=True)


def blocks(text):
    groups = text.split("row ")
    check(groups[0] == "", "bad census header")
    return ["row " + item for item in groups[1:]]


def replay_masks(exe, text, resume, jobs=1):
    rows = specification().splitlines(keepends=True)
    expected = blocks(text)
    check(len(rows) == len(expected) == 842, "census length")
    # Preflight the storage size on every opening before the long search.
    sizes = subprocess.check_output([exe, "--levels"], input="".join(rows), text=True)
    check([line.split() for line in sizes.splitlines()] ==
          [block.splitlines()[0].split()[1:4] for block in expected], "level sizes")
    wide = {}
    for line, row in zip(sizes.splitlines(), rows, strict=True):
        label, hi, lo = line.split()
        if max(int(hi), int(lo)) > 256:
            _, n, _, key = row.split()
            entry = Opening(int(n), key)
            wide[label] = len(entry.high), len(entry.low)
            check(wide[label] == (int(hi), int(lo)), "large level disagrees")
    check(wide == {"15.288": (176,263), "15.395": (263,176)}, "large levels")
    print("842 level sizes verified, including both 263-word levels", flush=True)
    reused = 0
    if resume:
        # A cached shard must agree with the public transcript before reuse.
        # Only a clean run recomputes every shard.
        fingerprint = sha256((HERE/"census.cpp").read_bytes() +
                             (HERE/"openings.py").read_bytes() +
                             text.encode("ascii")).hexdigest()
        resume = resume/fingerprint
        resume.mkdir(parents=True, exist_ok=True)
    pending = []
    checked = 0
    for i in range(0, len(rows), 6):
        target = "".join(expected[i:i+6])
        saved = resume/f"{i:03}.txt" if resume else None
        if saved and saved.exists():
            check(saved.read_text(encoding="ascii") == target, f"bad checkpoint {i}")
            checked += len(rows[i:i+6])
            reused += 1
        else:
            pending.append((i, target, saved))

    def compute(i, target, saved):
        shard = rows[i:i+6]
        result = subprocess.check_output([exe], text=True, input="".join(shard))
        check(result == target, f"mask certificate differs at shard {i}")
        if saved:
            with tempfile.NamedTemporaryFile(mode="w", dir=resume, encoding="ascii",
                                             delete=False) as stream:
                stream.write(result)
            Path(stream.name).replace(saved)
        return len(shard)

    if pending:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = [pool.submit(compute, *entry) for entry in pending]
            try:
                for task in as_completed(tasks):
                    checked += task.result()
                    print(f"{checked} of {len(rows)} two-layer cases checked", flush=True)
            except BaseException:
                for task in tasks:
                    task.cancel()
                raise
    check(checked == len(rows), "incomplete census")
    print(f"census matched, {reused} shards reused", flush=True)


def reconstruct(text):
    spec = list(cases())
    keys = {k: row for k, _, _, row in spec}
    records, audit, answer = [], [], []
    totals = [0]*4
    survivors = set()
    pins, tests = [], []
    sixteen_keys = {tag: key for tag, _, _, key in sixteen.schedule()}
    cases_to_pin = {"15.225": 192, "15.235": 193}
    for tag, start, pairs in read_census(text, spec):
        numbers, group = histories(start, pairs)
        if start.n == 15 and group:
            survivors.add(tag)
        if tag in cases_to_pin:
            index = cases_to_pin[tag]
            words = sixteen.obstruction(index, start, group)
            key = sixteen_keys[f"16.{index}"]
            pins.append(f"16.{index} {tag} {len(group)}\n")
            tests.append(f"{key} {len(group)}\n")
            for w, signal in zip(words, group, strict=True):
                pins.append(f"{w}\n")
                tests.append(f"{w} {record(signal)}\n")
        counts = Counter()
        lines = []
        for signal in group:
            count = eliminate(start, signal)
            counts.update(count)
            lines.append(f"{record(signal)} {count[1]} {count[2]}\n")
        row = [len(pairs), *numbers, len(group), counts[1], counts[2]]
        message = f"{tag} " + " ".join(map(str,row))
        print(message, flush=True)
        records.append(message + "\n")
        records.extend(lines)
        audit.append(f"{tag} {start.n} {keys[tag]} {len(group)}\n")
        audit.extend(lines)
        answer.append(f"{tag} {len(group)} {counts[1]} {counts[2]}\n")
        totals[0] += len(pairs)
        totals[1] += len(group)
        totals[2] += counts[1]
        totals[3] += counts[2]
    check(tuple(totals) == TOTAL, f"unexpected totals {totals}")
    return ("".join(records), "".join(audit), "".join(answer),
            survivors, "".join(pins), "".join(tests))


def check_openings(work, survivors, pins, tests):
    check(pins.encode("ascii") == lzma.decompress((HERE/"pins.xz").read_bytes()),
          "missing-edge certificate differs")
    words = subprocess.check_output([work/"pins"], text=True, input=tests)
    check(words == "2422\n", "obstruction count")
    print("2422 obstructions verified one word at a time", flush=True)
    all_rows = list(cases()) + list(sixteen.schedule())
    rows = "".join(f"{tag} {n} {int(tag in survivors)} {key}\n"
                   for tag, n, _, key in all_rows)
    bins = sixteen.classify(survivors)
    histogram = "".join(" ".join(map(str, [side, *(b[i] for i in range(9))])) + "\n"
                        for side, b in enumerate(bins))
    counts = subprocess.check_output([work/"cover"], text=True, input=rows)
    check(counts == "punctures 1603 9 0\n" + histogram + COVER, "coverage mismatch")
    print(counts, end="", flush=True)


def verify_companions(executable, data, expected):
    # Check the per-history counts inside audit.cpp and the group totals here.
    result = subprocess.check_output([executable], text=True, input=data)
    rows = [s.split() for s in result.splitlines()]
    check(all(len(row) == 6 for row in rows), "incomplete audit")
    check([row[:4] for row in rows] == [s.split() for s in expected.splitlines()],
          "independent companion audit differs")
    totals = tuple(sum(int(row[i]) for row in rows) for i in (4, 5))
    check(totals == (2258896, 43488), "audit completion counts")
    print(f"{totals[0]} completions, {totals[1]} partner checks", flush=True)


def replay(work, resume, jobs=1):
    compile_programs(work)
    controls.run(work/"census")
    sixteen.verify_inputs()
    masks = lzma.decompress((HERE/"masks.xz").read_bytes()).decode("ascii")
    replay_masks(work/"census", masks, resume, jobs)
    print("opening pairs masks factors arms histories g1 g2", flush=True)
    result, audit, answer, survivors, pins, tests = reconstruct(masks)
    check(result.encode("ascii") == lzma.decompress((HERE/"histories.xz").read_bytes()),
          "physical histories differ")
    check_openings(work, survivors, pins, tests)
    print("checking by direct matching completion", flush=True)
    verify_companions(work/"audit", audit, answer)
    print("all signal tests passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--resume", type=Path,
                        help="keep and reuse matching six-case census shards here")
    parser.add_argument("--jobs", type=int, default=1,
                        help="number of concurrent mask enumerations (default 1)")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="selector-") as directory:
        replay(Path(directory), args.resume, args.jobs)
