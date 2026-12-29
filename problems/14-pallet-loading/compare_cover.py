"""Check the fixed Cover IIIB comparison. See cover-comparison.md.

The lower bounds are checked directly from fresh layouts. The independent
upper test enumerates finite samples, using no project classifier code.
Only the last comparison imports the project's arithmetic classifier.
"""
from collections import Counter
from csv import DictReader
from functools import lru_cache
from hashlib import sha256
from io import StringIO
from itertools import combinations
from pathlib import Path
import argparse
import subprocess

DIGESTS = (
    "661382394efd139e751405e813803a7a1d23a1e414359920794dc25c3b27d5b4",
    "d84826682ad3d7d7ef61682747c8c2b0794d23e0e625e0c0572082c74de0c078",
    "3dc9b1c73494c24c9330c80b4347bcf4544c7a99434fa55065610a34e52886de",
)


def read(rows):
    table = {}
    for r in DictReader(StringIO(rows), delimiter="\t"):
        key = tuple(map(int, (r["L"], r["W"], r["l"], r["w"])))
        assert key not in table
        table[key] = r
    return table


def inputs(files):
    assert tuple(sha256(f).hexdigest() for f in files) == DIGESTS
    data, claimed, witness = (s.decode() for s in files)
    table, closed = read(data), read(claimed)
    assert len(table) == 684 and len(closed) == 158
    assert set(closed) == {k for k, r in table.items() if r["our_result"] == "UNSAT(LB+1)"}
    assert Counter(r["our_result"] for r in table.values()) == {
        "UNSAT(LB+1)": 158, "unknown": 525, "closed_by_lobato_cplex": 1}
    for (w, h, a, b), r in table.items():
        n = int(r["LB_RPA"])
        assert n + 1 == int(r["UB_2009"])
        assert w*h - (n+1)*a*b == int(r["waste_at_UB"])
        if (w, h, a, b) in closed:
            c = closed[w, h, a, b]
            assert (n, n+1) == (int(c["optimum"]), int(c["old_UB"]))
            assert w*h - n*a*b == int(c["waste_at_opt"])
    grids = [(*map(int, s.split()), 1, 1) for s in witness.splitlines()
             if s and not s.startswith("#")]
    geometry((87, 52, 11, 3), 136, grids)
    return table


def geometry(dims, expected, grids):
    w, h, a, b = dims
    assert sum(i*j for x, y, u, v, i, j in grids) == expected
    boxes = []
    for x, y, u, v, i, j in grids:
        assert (u, v) in {(a, b), (b, a)} and i > 0 and j > 0
        assert 0 <= x <= w-u*i and 0 <= y <= h-v*j
        boxes.append((x, y, x+u*i, y+v*j))
    for (x, y, X, Y), (p, q, P, Q) in combinations(boxes, 2):
        assert X <= p or P <= x or Y <= q or Q <= y


def sample_sizes(w, m):
    q, r = divmod(w, m)
    return [(q, m-r)] + ([(q+1, r)] if r else [])


@lru_cache(maxsize=512)
def capacity(h, m, e, q):
    """Among q lines, maximize total m-length pieces given X e-length ones.

    The returned tuple is indexed by X. A single line contains t pieces of
    length e and at most floor((h-te)/m) of length m. Convolve q times.
    """
    if q == 0:
        return (0,)
    old = capacity(h, m, e, q-1)
    cap = [-1]*(len(old)+h//e)
    for t in range(h//e+1):
        extra = (h-t*e)//m
        for i, v in enumerate(old):
            if v+extra > cap[t+i]:
                cap[t+i] = v+extra
    return tuple(cap)


def sample(w, h, m, e, x, y):
    """Necessary test with x tiles of width m and y of height m.

    Each column residue sample of size q sees all x width-m tiles once.
    Its incidences with height-m tiles number at most capacity[q][x].
    All samples combined see e*y such incidences. Row samples are dual.
    A column and row sample have q*s intersections, consuming one for
    every such incidence on either side. To relax the physical problem
    keep each group's maximum column count z. Each row count then has
    upper bound q*s-z for every group q, in addition to its own capacity.
    """
    cols, rows = [], []
    for q, k in sample_sizes(w, m):
        cap = capacity(h, m, e, q)
        if x >= len(cap):
            return False
        cols.append((q, k, cap[x]))
    if sum(k*c for q, k, c in cols) < e*y:
        return False
    for s, k in sample_sizes(h, m):
        cap = capacity(w, m, e, s)
        if y >= len(cap):
            return False
        rows.append((s, k, cap[y]))
    if sum(k*c for s, k, c in rows) < e*x:
        return False

    # Enumerate the first maximum. For two column groups use the smallest
    # sufficient second maximum, as increasing it can only hurt the rows.
    q, k, cap = cols[0]
    for z in range(cap+1):
        left = e*y-k*z
        if len(cols) == 1:
            if left > 0:
                continue
            total = sum(r*min(c, q*s-z) for s, r, c in rows)
        else:
            Q, K, C = cols[1]
            Z = max(0, (left+K-1)//K)
            if Z > C:
                continue
            total = sum(r*min(c, q*s-z, Q*s-Z) for s, r, c in rows)
        if total >= e*x:
            return True
    return False


def possible(dims, n):
    w, h, a, b = dims
    return any(sample(w, h, a, b, x, n-x) and sample(w, h, b, a, n-x, x)
               for x in range(n+1))


def check(table, layouts=None, project=True):
    if project:
        from classify import classify
        from sample_peaks import projection
        from side_three import side_three
        from three import optimum
        assert optimum(side_three(87, 52, 11, 3)) == 136
        assert classify(87, 52, 11, 3, 137).result == "NO"
    counts, reasons, fresh, missed = Counter(), Counter(), Counter(), []
    for index, (dims, r) in enumerate(table.items()):
        n = int(r["LB_RPA"])
        status = r["our_result"]
        if layouts is not None:
            k, *data = map(int, layouts[index].split())
            grids = [data[i:i+6] for i in range(0, len(data), 6)]
            geometry(dims, k, grids)
            if k != n:
                missed.append((dims, k, n))
        assert possible(dims, n)
        excluded = not possible(dims, n+1)
        fresh[status, excluded] += 1
        if not project:
            continue
        test = projection(*dims, n+1)
        assert test.excluded(limit=None) == excluded, (dims, n, excluded)
        result = classify(*dims, n+1)
        counts[status, result.result] += 1
        reasons[status, result.proof] += 1
        if excluded:
            assert result.result == "NO"
    if project:
        print("Classifier", counts)
        print("Reasons", reasons)
    print("Independent sample exclusions", fresh)
    if layouts is not None:
        assert len(layouts) == len(table)
        print("Layout count mismatches", len(missed), missed[:6])
        assert not missed
        print("Lower layouts passed", len(table))
    print("Independent checks completed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions remain enabled.")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("status", type=Path)
    p.add_argument("closed", type=Path)
    p.add_argument("witness", type=Path)
    p.add_argument("--five", type=Path, help="compiled five.cpp executable")
    p.add_argument("--standalone", action="store_true",
                   help="run the finite checks without importing the project classifier")
    args = p.parse_args()
    table = inputs([f.read_bytes() for f in (args.status, args.closed, args.witness)])
    layouts = None
    if args.five:
        rows = [" ".join(map(str, (*dims, r["LB_RPA"]))) for dims, r in table.items()]
        layouts = subprocess.run([str(args.five.resolve())], input="\n".join(rows)+"\n",
                                 check=True, text=True, stdout=subprocess.PIPE).stdout.splitlines()
    check(table, layouts, not args.standalone)
