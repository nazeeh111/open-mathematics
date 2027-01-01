"""Generate and replay the complete reversal tables in loads-counts.txt.

Use Python 3.10 or newer, ordinary assertions and a C++17 compiler with
__int128. Use --emit to print the table instead of comparing it.
"""
import argparse
import difflib
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from load_cases import fixture, block_function, path_table

if not __debug__:
    raise SystemExit("Use ordinary assertions")
HERE = Path(__file__).resolve().parent


def run(stem, arg=(), data=""):
    fd, name = tempfile.mkstemp(dir=HERE, prefix="check-"+stem+"-")
    os.close(fd)
    exe = Path(name)
    try:
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        "-Wall", "-Wextra", stem+".cpp", "-o", exe],
                       cwd=HERE, check=True)
        return [subprocess.run([exe, *args], input=data, cwd=HERE, text=True,
                               check=True, stdout=subprocess.PIPE).stdout
                for args in arg or [()]]
    finally:
        exe.unlink(missing_ok=True)


def edge(g, i, j):
    return (g[i] >> j) & 1


def prime(g):
    n = len(g)
    for i, j in combinations(range(n), 2):
        a = (1 << i) | (1 << j)
        b = 1 << j
        while b:
            k = (b & -b).bit_length()-1
            b ^= 1 << k
            new = (g[k] ^ g[i]) & ~a
            b |= new
            a |= new
        if a != (1 << n)-1:
            return False
    return True


def strong(g, removed=()):
    a = ((1 << len(g))-1) ^ sum(1 << i for i in removed)
    start = a & -a
    for reverse in (False, True):
        reach = todo = start
        while todo:
            b = todo & -todo
            todo ^= b
            w = g[b.bit_length()-1]
            new = a & (~w if reverse else w) & ~reach
            reach |= new
            todo |= new
        if reach != a:
            return False
    return True


def read_paths(lists, n):
    v = [[(0,)*(n+1)]*n for _ in range(n)]
    seen = set()
    for _ in range(n*(n-1)):
        i, j, *a = map(int, next(lists).split())
        assert 0 <= i < n and 0 <= j < n and i != j and (i, j) not in seen
        assert len(a) == n-1 and min(a) >= 0
        seen.add((i, j))
        v[i][j] = (0, 0, *a)
    return tuple(map(tuple, v))


def small_input(graphs):
    return "".join(f"{len(g)} " + " ".join(map(str, g)) + "\n" for g in graphs)


def all_cases():
    lines = (HERE/"loads-rows.txt").read_text().splitlines()
    cases = {s: tuple(map(int, row)) for s, *row in (line.split() for line in lines)}
    assert list(cases) == ["W11", "W15", "C17", "P17", "B18", "B27"]
    return cases


def make(audit=False):
    cases = all_cases()
    checks = [fixture(7, w) for w in (2, 3)]
    src = small_input([*list(cases.values())[:-1], *checks])
    sm, = run("load-small", data=src)
    big, = run("load-basin", data=" ".join(map(str, cases["B27"]))+"\n")
    b7, b19 = run("load-blocks", [("7",), ("19",)])
    if audit:
        from load_audit import verify_small, audit_blocks, audit_large
        packed, = run("load-packing")
        direct, = run("load-direct", data=small_input(list(cases.values())[:-1]))
        stream = iter(direct.splitlines())
    small = iter(sm.splitlines())
    basin = iter(big.splitlines())
    for name, g in cases.items():
        paths = read_paths(basin if name == "B27" else small, len(g))
        if audit and name != "B27":
            verify_small(stream, g, paths)
        yield name, g, paths
    if audit:
        assert next(stream, None) is None
        print("Recounted every deletion and reversal through order 18.", file=sys.stderr)
    read = block_function(7, b7)
    if audit:
        audit_blocks(packed, 7, read)
    for w, g in zip((2, 3), checks):
        check = path_table(7, w, read)
        assert check == read_paths(small, len(g))
        if audit:
            audit_large(packed, 7, w, g, check)
    assert next(small, None) is None and next(basin, None) is None
    read = block_function(19, b19)
    if audit:
        audit_blocks(packed, 19, read)
    pair = [fixture(19, w) for w in (2, 3)]
    assert pair[0][:2] == pair[1][:2]
    assert list(map(int.bit_count, pair[0])) == list(map(int.bit_count, pair[1]))
    for name, g, w in zip(("P43+", "P43-"), pair, (2, 3)):
        paths = path_table(19, w, read)
        if audit:
            audit_large(packed, 19, w, g, paths)
            print("Independent cycle and maximum checks passed for", name, file=sys.stderr)
        yield name, g, paths


def inspect(name, g, paths):
    n = len(g)
    assert strong(g)
    assert prime(g) == (name != "C17")
    assert all(0 <= v < (1 << n) and not (v >> i & 1) for i, v in enumerate(g))
    assert all(edge(g, i, j) + edge(g, j, i) == 1
               for i, j in combinations(range(n), 2))
    arcs = [(i, j) for i in range(n) for j in range(n) if edge(g, i, j)]
    assert all(paths[i][j][2] == 1 and paths[j][i][2] == 0 for i, j in arcs)
    for i, j in arcs:
        assert paths[j][i][3] == (g[j] & ~g[i] & ~(1 << i)).bit_count()
        assert paths[i][j][3] == (g[i] & ~g[j] & ~(1 << j)).bit_count()
    if name.startswith("P43"):
        assert all(strong(g, rem) for k in (1, 2)
                   for rem in combinations(range(n), k))
        assert not strong(g, (2, 3, 4))
        assert all(paths[i][j][3] > 0 for i, j in arcs)
    if name in ("P17", "C17"):
        assert not strong(g, (2,))
    # Every vertex used in a cycle has one entering and one leaving step.
    base = [0]*(n+1)
    for l in range(3, n+1):
        enter = [0]*n
        leave = [0]*n
        for i, j in arcs:
            mass = paths[j][i][l]
            leave[i] += mass
            enter[j] += mass
        assert leave == enter and sum(leave) % l == 0
        base[l] = sum(leave)//l
    orig = sum(base)
    out = [" ".join(map(str, [name, n, *g])),
           " ".join(map(str, ["base", orig, *base[3:]])),
           "tail head triangles shortcuts destroyed created total"]
    less = tied = 0
    # Compact, optional JSON for the interactive chart. A repeated pair
    # of length profiles is stored only once. Integers are decimal strings.
    indices, profiles, games = {}, [], []
    for i, j in arcs:
        f = paths[i][j][3:]
        b = paths[j][i][3:]
        after = orig+sum(f)-sum(b)
        assert all(base[l] >= b[l-3] for l in range(3, n+1))
        out.append(" ".join(map(str, (i, j, b[0], f[0], sum(b), sum(f), after))))
        less += after < orig
        tied += after == orig
        if (b, f) not in indices:
            indices[b, f] = len(profiles)
            profiles.append([" ".join(map(str, a)) for a in (b, f)])
        games.append([i, j, indices[b, f]])
    out.append(f"decreasing {less} tied {tied} increasing {len(arcs)-less-tied}")
    winners = {}
    for l in range(3, n+1):
        scores = {(i, j): sum(paths[j][i][l:]) for i, j in arcs}
        top = max(scores.values())
        pick = tuple((i, j) for i, j in arcs if scores[i, j] == top)
        signs = tuple((sum(paths[i][j][l:]) > top)-(sum(paths[i][j][l:]) < top)
                      for i, j in pick)
        winners.setdefault((pick, signs), []).append(l)
    for (pick, signs), cut in winners.items():
        assert cut == list(range(min(cut), max(cut)+1))
        row = " ".join(f"{i}>{j}:{k:+d}" for (i, j), k in zip(pick, signs))
        out.append(f"cutoffs {min(cut)} {max(cut)} leaders {row}")
    if name.startswith("P43"):
        sign = 1 if name == "P43+" else -1
        assert list(winners) == [(((0, 1),), (sign,))]
        assert paths[1][0][3] == 2 and paths[0][1][3] == 1
    if name.startswith("P43"):
        for length in range(3, n+1):
            difference = paths[0][1][length]-paths[1][0][length]
            assert difference != 0
            assert (difference > 0) == (name == "P43+" and length >= 32)
        assert less == 442 and tied == 0
        starts = [1+sum(sum(paths[i][j]) for j in range(n)) for i in range(n)]
        ends = [1+sum(sum(paths[j][i]) for j in range(n)) for i in range(n)]
        assert ends[0]*starts[1] > max(ends[i]*starts[j] for i, j in arcs
                                        if (i, j) != (0, 1))
    assert less > 0
    chart = dict(rows=[str(x) for x in g], base=" ".join(map(str, base[3:])),
                 profiles=profiles, games=games)
    return "\n".join(out)+"\n", chart


def compare_earlier(guide):
    """Check all overlapping published numbers without using them as inputs."""
    def lines(file):
        return (HERE/file).read_text().splitlines()

    def pair(case, i, j):
        v = guide[case]
        a = next(s for u, w, s in v["games"] if (u, w) == (i, j))
        return [list(map(int, p.split())) for p in v["profiles"][a]]

    windows = iter(lines("windows-counts.txt"))
    for case in ("W11", "W15"):
        obj = guide[case]
        n = len(obj["rows"])
        assert next(windows).split() == ["n", str(n), "rows", *obj["rows"]]
        base = list(map(int, obj["base"].split()))
        assert next(windows).split()[1:] == list(map(str, [sum(base), *base]))
        assert next(windows).startswith("tail head ")
        for a, b, _ in obj["games"]:
            i, j, tri, tot, *by = map(int, next(windows).split())
            assert (a, b) == (i, j)
            loss, gain = pair(case, i, j)
            assert tri == loss[0] and sum(by) == tot
            assert by == [x-y+z for x, y, z in zip(base, loss, gain)]
        signs = [sum(map(int, obj["profiles"][k][1].split())) -
                 sum(map(int, obj["profiles"][k][0].split())) for _, _, k in obj["games"]]
        assert next(windows) == f"decreasing {sum(z < 0 for z in signs)} tied {signs.count(0)}"
    assert next(windows, None) is None

    for case, source in (("B18", "score-basin-W.txt"),
                         ("B27", "score-basin-harden-check.txt")):
        data = lines(source)
        if case == "B18":
            head, totals, table = data[1], int(data[0].split()[1]), data[2:-1]
        else:
            head, totals = data[0], int(data[1].split()[2])
            assert len(data) == 7
            for item in data[2:]:
                tag, i, j, verb, signed = item.split()
                assert (tag, verb) == ("arc", "change")
                lost, made = map(sum, pair(case, int(i), int(j)))
                assert int(signed) == made-lost
            data = lines("score-basin-harden-all.txt")
            table = data[:-2]
        obj = guide[case]
        assert obj["rows"] == head.split()[1:]
        assert totals == sum(map(int, obj["base"].split()))
        seen = set()
        differences = {}
        for line in table:
            i, j, *values, change = map(int, line.split())
            for r in range(3):
                a, b = [v//3*3+(v+r)%3 for v in (i, j)]
                assert (a, b) not in seen
                seen.add((a, b))
                lost, created = map(sum, pair(case, a, b))
                assert created-lost == change
                differences[a, b] = change
                if case == "B18":
                    assert values == [totals+change]
                else:
                    assert values == [1+created, lost]
        assert len(seen) == len(obj["games"])
        label = "ties" if case == "B18" else "tied"
        counts = list(differences.values())
        row = (f"decreasing {sum(z < 0 for z in counts)} {label} {counts.count(0)}"
               f" increasing {sum(z > 0 for z in counts)}")
        if case == "B18":
            assert data[-1] == row
        else:
            assert data[-2] == row
            reach = [{i} for i in range(len(obj["rows"]))]
            for (u, v), sign in differences.items():
                if sign >= 0:
                    reach[u].add(v)
            for k in range(len(reach)):
                for r in reach:
                    if k in r:
                        r.update(reach[k])
            root = sorted(v for v in reach[0] if 0 in reach[v])
            assert data[-1] == "root component " + " ".join(map(str, root))
    print("Matched all 160 earlier profiles and all 504 basin changes.", file=sys.stderr)


def compare_lean(guide, file):
    """Tie the explicit Lean numerals to the two path tables."""
    import re
    src = (HERE/file).read_text()
    for case, suffix in (("P43+", "Plus"), ("P43-", "Minus")):
        entry = guide[case]
        base = sum(map(int, entry["base"].split()))
        def get(label, data):
            name = label+suffix
            m = re.search(r"^def "+name+r" : (?:List )?Nat := (\[[\d,\s]+\]|\d+)$",
                          src, flags=re.M)
            assert m and json.loads(m[1]) == data, name

        by_arc = {(i, j): [list(map(int, x.split())) for x in entry["profiles"][a]]
                  for i, j, a in entry["games"]}
        loss, gain = by_arc.pop((0, 1))
        get("rows", list(map(int, entry["rows"])))
        get("total", base)
        get("after", base+sum(gain)-sum(loss))
        get("lost", loss)
        get("made", gain)
        get("rival", [max(sum(b[i:]) for b, f in by_arc.values()) for i in range(41)])
    print("Matched all ten Lean data declarations.", file=sys.stderr)


def compare(name, text):
    saved = (HERE/name).read_text()
    if saved != text:
        err = difflib.unified_diff(saved.splitlines(True), text.splitlines(True),
                                   name, "regenerated")
        raise SystemExit("".join(err))
    print("Matched", name)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--emit", action="store_true")
    p.add_argument("--chart", help="also write an exclusive new JSON file")
    p.add_argument("--lean", action="store_true")
    p.add_argument("--audit", action="store_true")
    args = p.parse_args()
    out, guide = [], {}
    for name, g, paths in make(args.audit):
        line, guide[name] = inspect(name, g, paths)
        out.append(line)
    compare_earlier(guide)
    if args.emit:
        sys.stdout.write("".join(out))
    else:
        compare("loads-counts.txt", "".join(out))
    if args.chart:
        with open(args.chart, "x") as f:
            json.dump(guide, f, separators=(",", ":"))
    if args.lean:
        src = "Loads.lean" if (HERE/"Loads.lean").exists() else "lean/Loads.lean"
        compare_lean(guide, src)
        report = subprocess.run([os.environ.get("LEAN", "lean"), "-j2", src],
                                cwd=HERE, check=True, text=True,
                                stdout=subprocess.PIPE)
        compare("loads-axioms.txt", report.stdout)


if __name__ == "__main__":
    main()
