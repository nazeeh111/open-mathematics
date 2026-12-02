"""Count rank-seven pulling cones and their dual bridges on all catalogue inputs."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

from edge_budget import primal_facets
from fast_budget import verify_record
from verify import COUNTS, HERE, check


def bridge_count(rotation, active):
    depth = {}
    count = 0

    def visit(v, parent):
        nonlocal count
        depth[v] = len(depth)
        low = depth[v]
        for w in rotation[v]:
            if w == parent or w not in active:
                continue
            if w in depth:
                low = min(low, depth[w])
            else:
                below = visit(w, v)
                if below > depth[v]:
                    count += 1
                low = min(low, below)
        return low

    visit(min(active), None)
    check(set(depth) == active, "disconnected pulling dual")
    return count


def census(source, order):
    hashes = {name:digest for digest,name in
              (r.split() for r in (HERE / "inputs.sha256").read_text().splitlines())}
    file = f"nonham{order}m4.pc"
    data = (source / file).read_bytes()
    header = b">>planar_code<<"
    stride = 1+4*order
    check(sha256(data).hexdigest() == hashes[file] and data.startswith(header) and
          len(data) == len(header)+COUNTS[order]*stride, "invalid input")
    hist = Counter()
    for record in range(COUNTS[order]):
        start = len(header)+stride*record
        check(data[start] == order, "wrong order")
        rows = [data[start+1+4*v:start+5+4*v] for v in range(order)]
        check(all(row[-1] == 0 for row in rows), "bad terminator")
        rotation = [tuple(w-1 for w in row[:3]) for row in rows]
        facets, size = primal_facets(rotation)
        degree = Counter(v for f in facets for v in f)
        for apex,d in degree.items():
            if size-1-d == 7:
                active = {i for i,f in enumerate(facets) if apex not in f}
                hist[bridge_count(rotation, active)] += 1
    print(order, sum(hist.values()), dict(sorted(hist.items())), flush=True)


def check_c4_50(source, certificates):
    # McKay's cyclically four-connected subclass has its own file and count.
    data = (source / "nonham50c4.pc").read_bytes()
    digest = "5c97291dc37ca3e8241ca10842491d75b409f3141a04de223795714530c471b1"
    header = b">>planar_code<<"
    check(sha256(data).hexdigest() == digest and data.startswith(header) and
          len(data) == len(header)+126*201, "unexpected cyclically 4-connected catalogue")
    with certificates.open() as rows:
        for i in range(126):
            start = len(header)+201*i
            check(data[start] == 50, "wrong cyclically 4-connected order")
            neighbors = [data[start+1+4*v:start+5+4*v] for v in range(50)]
            check(all(row[-1] == 0 for row in neighbors), "bad terminator")
            rotation = [tuple(w-1 for w in row[:3]) for row in neighbors]
            verify_record(rotation, next(rows), 7)
        check(not rows.readline(), "extra certificate")
    print("order 50, cyclically four-connected only: 126 ordinary seven-edge exclusions")


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[2] == "--check-c4-50":
        check_c4_50(Path(sys.argv[1]), Path(sys.argv[3]))
    else:
        for order in map(int, sys.argv[2:] or COUNTS):
            census(Path(sys.argv[1]), order)
