#!/usr/bin/env python3
"""Check the evidence in the submitted papers or in the repository."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import mkdtemp

from pool import HERE, data, getroot, batch, digest, compile_cpp, write_atomic
from cover import CATALOGUE, EXPECTED

PAPER = HERE.parent
SOURCES = CATALOGUE.parent
TABLE = PAPER / "seven-table.tex"


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def run(*args, src=None, expect=None, quiet=False):
    res = subprocess.run(args, input=src, stdout=subprocess.PIPE, check=True)
    if expect is not None:
        need(res.stdout == expect, f"unexpected result from {args}")
    if not quiet:
        print(res.stdout.decode().strip(), flush=True)
    return res.stdout


def reject(*args, reason):
    r = subprocess.run(args, capture_output=True)
    need(r.returncode != 0 and reason in r.stderr, f"missed control {args}, {reason}")
    print("Rejected", reason.decode(), flush=True)


def python(script, *args, **kwargs):
    return run(sys.executable, "-B", HERE / script, *args, **kwargs)


def basic(folder, regenerate):
    # Audit ordered graph6 streams BEFORE any application-specific filtering.
    cat = compile_cpp(CATALOGUE, folder)
    sides = compile_cpp(SOURCES / "sides.cpp", folder)
    signed = compile_cpp(HERE / "small-replay.cpp", folder)
    with gzip.open(data, "rb") as f:
        rows = []
        for line in f:
            if line[0] > 76:
                break
            if line[0] >= 69:
                rows.append(line)
    longer = folder / "quartic-10-13.g6"
    longer.write_bytes(b"".join(row for row in rows if row[0]>=73))
    extended = folder / "quartic-12-13.g6"
    extended.write_bytes(b"".join(row for row in rows if row[0]>74))
    rows = [row for row in rows if row[0]<=74]
    quartic = folder / "quartic.g6"
    quartic.write_bytes(b"".join(rows))
    orbit = folder / "orbit.txt"
    run(cat, "6", "11", folder / "accepted", orbit, src=quartic.read_bytes())
    cores = folder / "cores.g6"
    run(sides, "8", "11", orbit, HERE / "fragments.g6", cores)
    expected = (HERE / "small.txt").read_bytes()
    small = b"".join(line for line in rows if 69 <= line[0] <= 73)
    small += b"".join(line for line in extended.read_bytes().splitlines(keepends=True)
                      if line[0] == 75)
    run(signed, src=small, expect=expected)
    if regenerate:
        python("small-search.py", src=small, expect=expected, quiet=True)
    table = TABLE if TABLE.exists() else HERE.parents[2] / "seven-table.tex"
    python("seven-replay.py", table, table.parent / "higher.tex")
    python("colours.py", table.parent)
    python("cumulant.py")
    python("marks.py")
    python("splice.py", table.parent / "responses.tex")
    python("cubic.py", table.parent / "cubic.tex")
    python("cycle.py", table.parent / "cycle.tex")
    if regenerate:
        python("seven-search.py", expect=table.read_bytes(), quiet=True)
    for prefix, source, proof in [
        ("pole", quartic, HERE / "poles.jsonl"),
        ("more-poles", longer, HERE / "more-poles.jsonl"),
        ("link", cores, HERE / "links.jsonl"),
    ]:
        python(prefix + "-replay.py", source, proof)
        if regenerate:
            python(prefix + "-search.py", src=source.read_bytes(), expect=proof.read_bytes(), quiet=True)

    long_orbit = folder / "orbits12-13.txt"
    long_frag = folder / "larger-fragments.g6"
    long_frag.write_bytes(gzip.decompress((HERE / "extra.g6.gz").read_bytes()))
    long_core = folder / "larger-cores.g6"
    run(cat, "12", "13", folder / "accepted-long", long_orbit, src=extended.read_bytes())
    run(sides, "12", "13", long_orbit, long_frag, long_core)
    paths_file = HERE / "handles.txt.gz"
    stars_file = HERE / "extra.jsonl.gz"
    python("extra-replay.py", cores, long_core, stars_file, paths_file,
           expect=(HERE / "extra-counts.txt").read_bytes())
    if regenerate:
        cpp = compile_cpp(HERE / "handles.cpp", folder)
        attempt = subprocess.run([cpp],input=long_core.read_bytes(),capture_output=True,check=True)
        need(attempt.stdout==gzip.decompress(paths_file.read_bytes()),"altered paths")
        remaining = folder / "remaining.txt"
        remaining.write_bytes(attempt.stderr)
        python("extra-search.py", cores, remaining, quiet=True,
               expect=gzip.decompress(stars_file.read_bytes()))
    python("higher.py", expect=(HERE / "higher.txt").read_bytes(), quiet=True)

    regions = compile_cpp(HERE / "regions.cpp", folder)
    forest = compile_cpp(HERE / "forest-replay.cpp", folder)
    contacts = HERE / "regions.txt"
    forest_data = gzip.decompress((HERE / "forests.txt.gz").read_bytes())
    run(regions, src=contacts.read_bytes(), quiet=True)
    run(forest, contacts, src=forest_data, expect=(HERE / "forest-counts.txt").read_bytes())
    if regenerate:
        python("forest-search.py", folder, expect=forest_data, quiet=True)

    # These independent arithmetic checks supplement the inequalities in the paper.
    python("costs.py", quiet=True)
    python("cut-costs.py", quiet=True)
    print("Rank inequalities and residual order lists passed.", flush=True)

    cubic = folder / "wrong-colour.tex"
    cubic.write_text((table.parent / "cubic.tex").read_text().replace("8&1&738405169", "8&2&738405169"))
    reject(sys.executable, HERE / "cubic.py", cubic, reason=b"inactive terminal colour")

    # Negative controls, including the only core needing the special order-9 choice.
    bad = folder / "incomplete.g6"
    bad.write_bytes(b"".join(cores.read_bytes().splitlines(keepends=True)[1:]))
    reject(sides, "8", "11", orbit, bad, folder / "out", reason=b"mass mismatch")
    bad = folder / "incomplete.jsonl"
    lines = (HERE / "links.jsonl").read_text().splitlines()
    for index, line in enumerate(lines):
        g, stars, paths = json.loads(line)
        if g == "H?opvbE":
            lines[index] = json.dumps([g, stars, []])
            break
    else:
        raise ValueError("missing core")
    bad.write_text("\n".join(lines) + "\n")
    reject(sys.executable, HERE / "link-replay.py", cores, bad, reason=b"order 9 fallback")
    bad.write_bytes(b"".join((HERE / "poles.jsonl").read_bytes().splitlines(keepends=True)[:-1]))
    reject(sys.executable, HERE / "pole-replay.py", quartic, bad, reason=b"bad short-pole")
    bad.write_bytes(b"".join((HERE / "more-poles.jsonl").read_bytes().splitlines(keepends=True)[1:]))
    reject(sys.executable, HERE / "more-poles-replay.py", longer, bad, reason=b"bad extended pole")
    bad.write_bytes(b"".join(contacts.read_bytes().splitlines(keepends=True)[1:]))
    with bad.open("rb") as stream:
        result = subprocess.run([regions], stdin=stream, capture_output=True)
    need(result.returncode != 0 and b"block coverage" in result.stderr, "missed R deletion")
    # Corrupt the first forest while retaining a well-formed graph.
    header = forest_data.splitlines()[0].split()[:3]
    result = subprocess.run([forest, contacts], input=b" ".join(header)+b" 1\n",
                            capture_output=True)
    need(result.returncode != 0 and b"forest certificate" in result.stderr,
         "missed forest corruption")
    print("Rejected a deleted region and an invalid forest.", flush=True)
    altered = folder / "wrong-odd-path.gz"
    routes = gzip.decompress(paths_file.read_bytes()).splitlines(keepends=True)
    first = routes[0].split()
    first[2] = b"a," + first[2].split(b",",1)[1]
    routes[0] = b" ".join(first) + b"\n"
    altered.write_bytes(gzip.compress(b"".join(routes)))
    # A one-vertex route cannot be a path between distinct terminals.
    reject(sys.executable, "-B", HERE / "extra-replay.py", "--control", altered, reason=b"non-simple path")
    bad = folder / "incorrect.tex"
    text = table.read_text()
    need("560/1367" in text, "expected double witness")
    bad.write_text(text.replace("560/1367", "560/560", 1))
    reject(sys.executable, HERE / "seven-replay.py", bad, reason=b"bad seven-vertex")


def triangle(cache, last, jobs, regenerate, replay_only):
    root = getroot(cache)
    ref = (HERE / "coverage.txt").read_text().splitlines()
    ref = [ref[0]] + [r for r in ref[1:] if int(r[:2]) <= last]
    expected = {row.split()[0]: row.split()[-1] for row in ref[1:]}
    print("Triangle cache", root, flush=True)
    files = batch(root, 6, last)
    need(set(expected) == {p.stem for p in files}, "coverage keys")
    for p in files:
        word = p.with_suffix(".words")
        if not word.exists() and int(p.stem[:2]) <= 11 and not regenerate:
            words = gzip.decompress((HERE / "samples" / (p.stem + ".gz")).read_bytes())
            need(hashlib.sha256(words).hexdigest() == expected[p.stem], "short sample")
            write_atomic(word, words)
        if word.exists():
            need(digest(word) == expected[p.stem], "stale or altered words " + p.name)
        elif replay_only:
            raise ValueError("missing " + str(word))
    if not replay_only and any(not p.with_suffix(".words").exists() for p in files):
        subprocess.run([sys.executable, "-B", HERE / "pool.py", cache, "6",
                        str(last), str(jobs)], check=True)
    subprocess.run([sys.executable, "-B", HERE / "validation.py", cache,
                    str(last), str(jobs)], check=True)
    obs = (root / f"coverage-{last}.txt").read_text().splitlines()
    need(obs == ref, "detailed coverage or digest mismatch")
    print("Verified all triangle records and SHA-256 digests through", last, flush=True)


def main():
    if not __debug__:
        raise ValueError("use Python without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    end = parser.add_mutually_exclusive_group(required=True)
    end.add_argument("--small", action="store_true", help="through 11 plus every auxiliary check")
    end.add_argument("--full", action="store_true", help="all orders in coverage.txt")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cache", type=Path, default=PAPER / ".build" / "verify")
    strategy = parser.add_mutually_exclusive_group()
    strategy.add_argument("--regenerate", action="store_true",
                          help="also regenerate small evidence (use an empty cache)")
    strategy.add_argument("--replay-only", action="store_true",
                          help="fail if a nonsample word file is absent")
    args = parser.parse_args()
    need(args.jobs >= 1, "invalid concurrency")
    for path, value in [
        (data, EXPECTED),
        (CATALOGUE, "f124983d266f2b8416429fdc2fd08506ac7db635597a70cf5df9dc4e160915ca"),
        (SOURCES / "sides.cpp", "45dcf22253ab11d96b55a97a6c49dbcc7286c0c1c3ebcb9c663ba67319c0e3ca"),
        (HERE / "fragments.g6", "4b1fbf2f52943c3f096c27838f79304df57b4d53ccefad19f25c20697bd36567"),
    ]:
        need(digest(path) == value, "input drift " + str(path))
    cache = args.cache.resolve()
    cache.mkdir(exist_ok=True, parents=True)
    evidence = Path(mkdtemp(prefix="checks-", dir=cache))
    print("Auxiliary inputs and controls", evidence, flush=True)
    basic(evidence, args.regenerate)
    max_order = int((HERE / "coverage.txt").read_text().splitlines()[-1][:2])
    triangle(cache, 11 if args.small else max_order, args.jobs, args.regenerate, args.replay_only)


if __name__ == "__main__":
    main()
