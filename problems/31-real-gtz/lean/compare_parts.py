"""Reconcile a depth-12 Lean traversal with the per-subtree C++ counts."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DEPTH = 12
INITIAL = 2099
JOBS = 1588
TOTAL = 4908373
HEADER = re.compile(
    r"prefix (\d+) jobs (\d+) depth (\d+) shard (\d+) of (\d+) offset (\d+)"
)


def require(test, detail):
    if not test:
        raise ValueError(detail)


def cpp_source():
    """Instrument the paper's unmodified program at the start of visit."""
    source = (ROOT.parent / "cover.cpp").read_text()
    marker = 'void visit(Box p,int depth) {'
    require(source.count(marker) == 1, 'unexpected visit definition')
    traced = r'''struct Trace {
  int depth; Z begin;
  ~Trace() { if(depth==12) std::cerr << (nodes-begin) << "\n"; }
};
void visit(Box p,int depth) {
    Trace trace{depth,nodes};'''
    return source.replace(marker, traced)


def read_counts(path):
    counts = [int(s) for s in path.read_text().splitlines()]
    require(len(counts) == JOBS, f"expected {JOBS} counts in {path}")
    require(all(n > 0 and n % 2 for n in counts), f"invalid tree size in {path}")
    require(INITIAL + sum(counts) == TOTAL, f"wrong total in {path}")
    return counts


def collect(paths):
    """Accept logged prefixes only when the remaining indices are present."""
    seen = {}
    completed = set()
    parts = None
    for path in paths:
        lines = path.read_text().splitlines()
        header = HEADER.fullmatch(lines[0]) if lines else None
        require(header, f"missing header in {path}")
        initial, jobs, depth, shard, n, offset = map(int, header.groups())
        require((initial, jobs, depth) == (INITIAL, JOBS, DEPTH),
                f"unexpected prefix in {path}")
        if parts is None:
            parts = n
        require(0 <= shard < n == parts <= JOBS, f"bad shard in {path}")
        require(offset <= jobs, f"bad offset in {path}")
        i = offset + (shard - offset) % n
        for line_no, line in enumerate(lines[1:], 2):
            if line == "done":
                require(line_no == len(lines) and i >= jobs and shard not in completed,
                        f"invalid completion in {path}")
                completed.add(shard)
                break
            require(re.fullmatch(r"\d+ \d+", line), f"bad line {line_no} in {path}")
            index, count = map(int, line.split())
            require(index == i and index < jobs, f"unexpected job {index} in {path}")
            require(index not in seen, f"duplicate job {index}")
            require(count > 0 and count % 2, f"failed or invalid job {index}")
            seen[index] = count
            i += n
    require(parts is not None and len(completed) == parts, "missing completed shard")
    require(len(seen) == JOBS, f"got {len(seen)} of {JOBS} jobs")
    return [seen[i] for i in range(JOBS)]


def main(args):
    if args == ["cpp-source"]:
        sys.stdout.write(cpp_source())
        return
    reference = read_counts(ROOT / "frontier-counts.txt")
    if len(args) == 2 and args[0] == "cpp":
        actual = read_counts(Path(args[1]))
    elif len(args) >= 2 and args[0] == "lean":
        actual = collect(map(Path, args[1:]))
    else:
        raise SystemExit("Use cpp-source, cpp COUNTS, or lean LOG [LOG ...]")
    for i, (a, b) in enumerate(zip(actual, reference, strict=True)):
        require(a == b, f"job {i} returned {a}, expected {b}")
    print(f"PASS {JOBS} matching subtrees, {INITIAL} initial nodes, "
          f"{INITIAL + sum(actual)} nodes overall")


if __name__ == "__main__":
    main(sys.argv[1:])
