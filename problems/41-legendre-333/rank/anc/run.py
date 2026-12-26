"""Restartable launchers for the rank-three computations.

Only use a local cache under your own control. To verify from source, pass
a new directory. Receipts check uniformity on restart, not mathematical
correctness of an untrusted result.
"""

import argparse
import fcntl
import hashlib
import json
import os
import subprocess
from pathlib import Path

if not __debug__:
    raise SystemExit("run without -O")
HERE = Path(__file__).resolve().parent


def digest(b):
    return hashlib.sha256(b).hexdigest()


def write(path, b):
    f = path.with_suffix(path.suffix + ".part")
    f.write_bytes(b)
    f.replace(path)


def run(cache, name, cmd, source, stdin=b"", binary=False):
    # Output is usable only with its matching receipt. An interrupted
    # command leaves no such pair.
    path = cache / name
    receipt = cache / (name + ".json")
    key = digest(
        json.dumps(
            [cmd, [digest(p.read_bytes()) for p in source], digest(stdin)], separators=(",", ":")
        ).encode()
    )
    if receipt.exists():
        a, b = json.loads(receipt.read_text())
        if key != a or not path.is_file() or digest(path.read_bytes()) != b:
            raise ValueError(f"changed input or incomplete output for {name}, use a new cache")
        return path
    print("running", name, flush=True)
    if binary:
        temp = cache / (name + ".part")
        subprocess.run(cmd + ["-o", str(temp)], check=True)
        temp.replace(path)
    else:
        p = subprocess.run(cmd, input=stdin, stdout=subprocess.PIPE, check=True)
        write(path, p.stdout)
    write(receipt, (json.dumps([key, digest(path.read_bytes())]) + "\n").encode())
    return path


def build(cache, name):
    src = HERE / (name + ".cpp")
    cmd = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", str(src)]
    dependencies = [src]
    if b"field37.hpp" in src.read_bytes():
        dependencies.append(HERE / "field37.hpp")
    return run(cache, name, cmd, dependencies, binary=True)


def compute(cache, name, output, stdin=b"", args=()):
    exe = build(cache, name)
    return run(cache, output, [str(exe), *map(str, args)], [exe], stdin)


def order_nine(cache):
    first = compute(cache, "nine", "nine.txt").read_text().splitlines()
    second = compute(cache, "check_nine", "check_nine.txt").read_text().splitlines()
    assert first[0] == "centers 24 2"
    assert len(first) == 3 and len(second) == 2
    for i, j in zip(first[1:], second, strict=True):
        label, a, b, m, n, tag, hits = i.split()
        u, v, r, s, other = j.split()
        assert (label, tag) == ("pair", "matches")
        assert int(a) == int(u, 7) and int(b) == int(v, 7)
        assert m == n == r == s == "4165000" and hits == other == "0"
    print("Order-nine character and lag tests agree.")


def front(cache):
    from planes import partition
    from moments import catalogue

    data = compute(cache, "totals", "totals.txt").read_bytes()
    print(compute(cache, "check_totals", "count.txt", data).read_text().strip())
    compute(cache, "frames", "frames.txt", data)
    compute(cache, "check_frames", "check_frames.txt", data)
    return catalogue(partition(cache))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cache", type=Path)
    for stage in ("symmetric", "reflected", "rational", "binary", "affine", "all"):
        parser.add_argument("--" + stage, action="store_true")
    args = parser.parse_args()
    cache = args.cache.resolve()
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        import residues, terminal

        order_nine(cache)
        C = front(cache)
        a, lines = residues.validate(C)

        def execute(name, params, data):
            suffix = "-".join(map(str, params))
            out = name + "-" + suffix + "-" + digest(data)[:16] + ".txt"
            return compute(cache, name, out, data, params).read_text()

        if args.all or args.symmetric:
            terminal.symmetric(execute)
        if args.all or args.reflected:
            terminal.reflected(execute, C)
        if args.all or args.rational:
            terminal.rational(execute, C, a)
        if args.all or args.binary:
            terminal.binary(execute, C, lines)
        if args.all or args.affine:
            import affine

            affine.verify(execute, (cache / "totals.txt").read_bytes())
        if args.all:
            print("All rank-three terminal calculations passed.")


if __name__ == "__main__":
    main()
