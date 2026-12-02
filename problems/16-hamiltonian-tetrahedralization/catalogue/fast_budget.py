"""Independently check every integer facet-weight inequality in one catalogue."""
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from edge_budget import primal_facets
from verify import COUNTS, HERE, check


def verify_record(rotation, certificate, budget, bridgeless=False):
    mode, payload = certificate.rstrip().split(" ", 1)
    check(mode in ("W", "B"), "unknown certificate")
    weights = list(map(int, payload.split())) if mode == "W" else []
    gains = payload.encode("ascii")
    offset = 0
    facets, size = primal_facets(rotation)
    edges = {e for facet in facets for e in combinations(facet, 2)}
    edge_ids = [[0] * size for _ in range(size)]
    capacities = [0]
    for a,b in combinations(range(size), 2):
        if (a,b) not in edges:
            edge_ids[a][b] = edge_ids[b][a] = len(capacities)
            capacities.append(0)
    # Each apex contributes once per missing spoke. Index zero represents
    # a true hull edge, and its accumulated value is discarded.
    forbidden = {}
    if bridgeless:
        for a,b,c in facets:
            for u,v,w in ((a,b,c),(a,c,b),(b,c,a)):
                forbidden.setdefault((u,v), set()).add(w)
        for (u,v), tips in forbidden.items():
            common = {x for x in range(size) if x not in (u,v)
                      and not edge_ids[u][x] and not edge_ids[v][x]}
            forbidden[u,v] = common - tips
    covered = 0
    for a,b,c in facets:
        blocked = {a,b,c}
        if bridgeless:
            blocked |= forbidden[a,b] | forbidden[b,c] | forbidden[a,c]
        triples = [(i,j,k) for x,(i,j,k) in enumerate(zip(edge_ids[a],edge_ids[b],edge_ids[c]))
                   if x not in blocked]
        if (0,0,0) in triples:
            continue
        w = weights[covered] if mode == "W" else 1
        covered += 1
        for i,j,k in triples:
            if mode == "W":
                gain = w * (6 // ((i != 0) + (j != 0) + (k != 0)))
                capacities[i] += gain
                capacities[j] += gain
                capacities[k] += gain
            else:
                total = 0
                for spoke in (i,j,k):
                    if spoke:
                        gain = gains[offset] - ord("0")
                        offset += 1
                        check(0 <= gain <= 6, "invalid integer gain")
                        capacities[spoke] += gain
                        total += gain
                check(total == 6, "apex demand is not conserved")
    capacities.pop(0)
    if mode == "W":
        check(covered == len(weights), "wrong number of weights")
        check(all(w >= 0 for w in weights), "negative weight")
        demand = 6*sum(weights)
    else:
        check(offset == len(gains), "unused gains")
        demand = 6*covered
    check(demand > sum(sorted(capacities, reverse=True)[:budget]),
          "capacity covers demand")


def main(source, certificate, order, budget, bridgeless=False):
    digests = {n: d for d,n in (r.split() for r in (HERE / "inputs.sha256").read_text().splitlines())}
    data = source.read_bytes()
    check(sha256(data).hexdigest() == digests[f"nonham{order}m4.pc"], "bad digest")
    header = b">>planar_code<<"
    record = 1 + 4*order
    check(data.startswith(header) and len(data) == len(header) + record*COUNTS[order],
          "unexpected catalogue length")
    with certificate.open() as rows:
        for i in range(COUNTS[order]):
            pos = len(header) + record*i
            check(data[pos] == order, "bad order")
            rotation = []
            for v in range(order):
                start = pos + 1 + 4*v
                check(data[start+3] == 0, "bad row terminator")
                rotation.append(tuple(w-1 for w in data[start:start+3]))
            verify_record(rotation, next(rows), budget, bridgeless)
        check(rows.readline() == "", "extra weights")
    print(f"order {order}, budget {budget}: {COUNTS[order]} checked")


if __name__ == "__main__":
    check(sys.argv[5:] in ([], ["--bridgeless"]), "unknown option")
    main(Path(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]),
         bool(sys.argv[5:]))
