"""Recompute the two-level mask certificate by enumerating pairs of graph edges."""
import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from hashlib import sha256
from itertools import combinations_with_replacement
import lzma
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

from openings import check, specification

HERE = Path(__file__).resolve().parent


def direct(n, cost, key):
    """Tiny controls on full truth tables, keeping even dominated operands."""
    full = (1 << (1 << n)) - 1
    signals = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
    for t in (0, n):
        for i, port in enumerate(key[t:t+n]):
            j = ord(port)-65
            if i < j:
                a, b = signals[i], signals[j]
                signals[i], signals[j] = a & b, a | b
    high, low = (sum(1 << x for x in range(1 << n) if x.bit_count() == w)
                 for w in (n+1-cost, cost-1))
    pool = {a & (high | low) for a in signals}
    for _ in range(2):
        new = set()
        for a, b in combinations_with_replacement(pool, 2):
            new.update((a & b, a | b))
        pool = new
    # On the high level both operands of the last AND must be true.
    # The low level must have no word on which both are true.
    seen = set()
    for a, b in combinations_with_replacement(pool, 2):
        for y in (a & b, a | b):
            if (full ^ y) & high:
                continue
            mask = y & low
            if mask in seen:
                continue
            if mask == 0 or any(not mask & z for z in seen):
                return True
            seen.add(mask)
    return False


def controls(executable):
    rows, answers = [], []
    for n in (5, 6, 7, 8, 9):
        for gap in (1, 2, 3):
            def row(step):
                ports = [chr(i+65) for i in range(n)]
                for block in range(0, n, 2*step):
                    for i in range(block, min(block+step, n-step)):
                        ports[i], ports[i+step] = ports[i+step], ports[i]
                return "".join(ports)
            key = row(1) + row(gap)
            name = f"{n}-{gap}"
            k = (n+1)//2
            rows.append(f"{name} {n} {k} {key}\n")
            answers.append(f"{name} {int(direct(n, k, key))}\n")
    expected = "".join(answers)
    check(" 1\n" in expected and " 0\n" in expected, "need both control outcomes")
    actual = subprocess.check_output([executable, "--control"], text=True, input="".join(rows))
    check(actual == expected, "graph and truth-table controls disagree")
    print(f"{len(rows)} direct controls passed", flush=True)


def replay(executable, jobs, resume):
    source = specification()
    rows = source.splitlines(keepends=True)
    transcript = lzma.decompress((HERE/"masks.xz").read_bytes())
    blank, *body = transcript.split(b"row ")
    check(not blank and len(rows) == len(body) == 842, "opening count")
    expected = [b"row " + part for part in body]
    check(sum(part.count(b"\npair ") for part in body) == 1856, "pair count")
    if resume:
        digest = sha256((HERE/"graph.cpp").read_bytes() + Path(__file__).read_bytes() +
                        source.encode("ascii") + transcript).hexdigest()
        resume = resume/digest
        resume.mkdir(parents=True, exist_ok=True)

    def compute(i):
        target = expected[i]
        label = rows[i].split()[0]
        saved = resume/f"{i:03}.txt" if resume else None
        if saved and saved.exists():
            check(saved.read_bytes() == target, f"changed checkpoint for {label}")
            return 1
        actual = subprocess.check_output([executable], input=rows[i].encode("ascii"))
        check(actual == target, f"mask certificate mismatch at {label}")
        if saved:
            with tempfile.NamedTemporaryFile(dir=resume, delete=False) as stream:
                stream.write(actual)
            Path(stream.name).replace(saved)
        return 0

    count = reused = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(compute, i) for i in range(len(rows))]
        try:
            for task in as_completed(tasks):
                reused += task.result()
                count += 1
                if count % 20 == 0:
                    print(f"{count} of {len(rows)} openings checked", flush=True)
        except BaseException:
            for task in tasks:
                task.cancel()
            raise
    check(count == len(rows), "incomplete graph check")
    print(f"All {count} openings and 1856 mask pairs matched, {reused} checkpoints reused")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="concurrent graph workers")
    parser.add_argument("--resume", type=Path, help="save one checked record per opening")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    with tempfile.TemporaryDirectory(prefix="rank-graph-") as folder:
        exe = Path(folder)/"graph"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run([*compiler, "-O3", "-std=c++17", HERE/"graph.cpp", "-o", exe],
                       check=True)
        controls(exe)
        replay(exe, args.jobs, args.resume)


if __name__ == "__main__":
    main()
