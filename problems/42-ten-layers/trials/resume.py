"""Independent readback of a resumable constructive search. A failed run proves no exclusion."""
import argparse
import hashlib
import json
import lzma
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def need(q, message):
    if not q:
        raise ValueError(message)


def parse_code(text, n, depth, first):
    need(len(text) == n*depth, "wrong code length")
    result = []
    for t in range(depth):
        mate = [ord(c)-ord(first) for c in text[t*n:(t+1)*n]]
        need(all(0 <= j < n and mate[j] == i for i, j in enumerate(mate)), "broken matching")
        result.append([(i, j) for i, j in enumerate(mate) if i < j])
    return result


def bit_table(n):
    full = (1 << (1 << n))-1
    return [full // ((1 << (2 << i))-1) * (((1 << (1 << i))-1) << (1 << i))
            for i in range(n)]


def apply(columns, rows):
    out = columns[:]
    for row in rows:
        for i, j in row:
            out[i], out[j] = out[i] & out[j], out[i] | out[j]
    return out


def errors(wire):
    bad = 0
    for x, y in zip(wire, wire[1:]):
        bad |= x & ~y
    return bad


def templates(data):
    tables = data["templates"]
    need(set(tables) == {"scratch", "seventeen", "eighteen"}, "source groups")
    source = bit_table(9)
    done = set()
    for group in tables.values():
        need(len(group) == 650, "number of starts")
        for pair in group:
            need(len(pair) == 2, "template pair")
            for code in pair:
                if code not in done:
                    rows = parse_code(code, 9, 9, "0")
                    need(not errors(apply(source, rows)), "template fails")
                    done.add(code)
    print(len(done), "different nine-wire sorters verified")


def ternary():
    size = 3**9
    full = (1 << size)-1
    lower, upper = [], []
    for i in range(9):
        stride = 3**i
        low = ((1 << stride)-1) * (full // ((1 << (3*stride))-1))
        lower.append(low << (2*stride))
        upper.append(full ^ low)
    raw = lower + upper
    ordered = raw[:]
    for i in range(1, 18):
        for j in range(i, 0, -1):
            a, b = ordered[j-1:j+1]
            ordered[j-1], ordered[j] = a & b, a | b
    pure_left, pure_right = full, full
    for x, y in zip(lower, upper):
        pure_left &= ~x
        pure_right &= y
    return raw, ordered, pure_left | pure_right


def score(rows, samples):
    raw, target, pure = samples
    start = [0]*18
    need(len(rows[0]) == 9, "incomplete first row")
    for i, j in rows[0]:
        need(i < 9 <= j, "first-row labels")
        start[i], start[j] = raw[i], raw[9+i]
    final = apply(start, rows[1:])
    incorrect = errors(final)
    lost = sum((a & ~b).bit_count() for a, b in zip(final, target))
    distance = sum(i*(b.bit_count()-a.bit_count()) for i, (a, b) in enumerate(zip(final, target)))
    return lost, incorrect.bit_count(), (incorrect & pure).bit_count(), distance


def inspect(text, sample):
    header, *codes = text.splitlines()
    counts = list(map(int, header.split()))
    need(len(counts) == 6 and min(counts) >= 0 and counts[0], "invalid counters")
    need(1 <= len(codes) <= 88 and len(set(codes)) == len(codes), "population")
    scores = [score(parse_code(w, 18, 10, "A"), sample) for w in codes]
    need(scores == sorted(scores), "score order")
    print("Cycle", counts[1], "with", len(codes), "networks. First score", scores[0])
    return counts, scores[0]


def fixed(data):
    sys.path.insert(0, str(ROOT.parent))
    from check import parse_rows
    sample = ternary()
    counts, top = inspect(data["checkpoint"], sample)
    need(counts[1:] == [30000, 4948769, 33880312, 246290, 246290], "unexpected checkpoint")
    rows = parse_rows(data["candidate"].splitlines(), 18, 10)
    metric = score(rows, sample)
    nbad = errors(apply(bit_table(18), rows)).bit_count()
    print("Saved candidate fails", metric[1], "of", 3**9, "first-layer words and",
          nbad, "of", 2**18, "original inputs")
    need(metric == top and metric[1] == 42, "saved score")
    return sample


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--work", type=Path, help="directory for a continued search")
    cli.add_argument("--until", type=int, help="absolute cycle to reach, starting at 30000")
    cli.add_argument("--controls", action="store_true", help="compile and test the search engine")
    args = cli.parse_args()
    payload = (ROOT/"checkpoint.json.xz").read_bytes()
    need(hashlib.sha256(payload).hexdigest() == "ef8c3193b57385d8a18b2230a5db8399ace28c96f922279a1afba0511bd5e1ef", "different archive")
    data = json.loads(lzma.decompress(payload))
    templates(data)
    sample = fixed(data)
    need((args.until is None) == (args.work is None), "use --work together with --until")
    if not args.controls and not args.work:
        return
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory(prefix="layers-") as folder:
        home = Path(folder)
        exe = home / "anneal"
        subprocess.run([*compiler, "-O3", "-std=c++17", str(ROOT/"anneal.cpp"),
                        "-o", str(exe)], check=True)
        if args.controls:
            subprocess.run([exe, ROOT.parent/"networks"], cwd=home, check=True)
        if args.work is None:
            return
        args.work.mkdir(parents=True, exist_ok=True)
        target = args.work.resolve()
        base = target/"run"
        state = target/"run.state"
        winner = target/"run.winner"
        from check import check, read_network
        if winner.exists():
            check(18, read_network(winner, 18, 10))
            return
        if not state.exists():
            need(not any(target.iterdir()), "use an empty directory to start")
            with state.open("x") as f:
                f.write(data["checkpoint"])
        need(not state.is_symlink(), "expected a local state file")
        counts, _ = inspect(state.read_text(), sample)
        need(counts[1] <= args.until < 2**31, "check --until")
        for group, pairs in data["templates"].items():
            (home/("halves-"+group+".data")).write_text(
                "".join("t "+a+" "+b+"\n" for a, b in pairs))
        subprocess.run([exe, "18", "10", str(args.until), "7", "170", "640",
                        "628109", base], cwd=home, check=True)
        if winner.exists():
            check(18, read_network(winner, 18, 10))
            return
        after, _ = inspect(state.read_text(), sample)
        need(after[1] == args.until, "unexpected stopping point")


if __name__ == "__main__":
    main()
