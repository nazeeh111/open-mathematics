"""Construct first-encounter certificates on a centre with one exterior block.

Success of the generator is never taken as a refutation. The independent
test in branch.py reads the witnesses and splits on all possible exchanges.
"""
from pathlib import Path
from struct import pack
from itertools import combinations
import json
import lzma
import sys

from centres import bits, decode, require
from branch import verify_side


def refute(m, rows, sign, masks):
    if not masks:
        return None
    d = len(rows)
    k = len(masks)
    n = m+k
    end = 1 << n
    offset = 0 if sign else k
    free = []
    present = set()
    for t, row in enumerate(rows):
        used = {i+offset for g in row for i in g}
        free.append(set(range(n)) - used)
        present.update((t, i+offset, j+offset) for i, j in row)
    excluded = {(t, i, j) for t in range(d)
                for i, j in combinations(range(offset, offset+m), 2)}
    # Ascending inequalities on the cut, indexed by the smaller endpoint.
    links = []
    for e, mask in enumerate(masks):
        for j in bits(mask):
            links.append((j, m+e) if sign else (e, k+j))
    path = {}
    tests = []
    for x in range(end):
        if any(x >> i & 1 and not x >> j & 1 for i, j in links):
            continue
        if x == end-(1 << (n-x.bit_count())):
            path[x] = (x,)*(d+1)
            continue
        i = (x & -x).bit_length()-1
        j = (end-1-x).bit_length()-1
        require(i < j, "wrong inversion")
        tests.append((j-i, x, i, j))
    # Add exterior wires in order of increasing distance from the centre.
    tests.sort(key=lambda q: (max(0, q[3]-m+1 if sign else k-q[2]), q[0], q[1]))
    log = bytearray()

    def walk(r):
        while r < len(tests):
            _, x, a, b = tests[r]
            r += 1
            lo = path[x ^ (1 << a)]
            hi = path[x ^ (1 << b)]
            other = path[x ^ (1 << a) ^ (1 << b)]
            options = []
            hit = None
            for t in range(d):
                i, j = bits(hi[t] ^ lo[t])
                edge = (t, i, j)
                if edge in present:
                    hit = t
                    break
                if i in free[t] and j in free[t] and edge not in excluded:
                    options.append(edge)

            def meet(t):
                path[x] = tuple(v if h > t else (v ^ lo[h] ^ hi[h])
                                for h, v in enumerate(other))

            if hit is not None and not options:
                meet(hit)
                continue
            log.extend(pack("<H", x))
            for e in options:
                t, i, j = e
                present.add(e)
                free[t].difference_update((i, j))
                meet(t)
                if walk(r):
                    return True
                free[t].update((i, j))
                present.remove(e)
                excluded.add(e)
            if hit is not None:
                meet(hit)
                if walk(r):
                    return True
            excluded.difference_update(options)
            return False
        return True

    return None if walk(0) else bytes(log)


def encode(items):
    records = []
    for code, low, high in items:
        if len(records) % 64 == 0:
            print("Pattern", len(records), flush=True)
        rows = decode(code, 7)
        for sign, masks in enumerate((low, high)):
            proof = refute(7, rows, sign, masks)
            if proof is not None:
                verify_side(7, rows, sign, masks, proof)
                records.append([code, low, high, sign, proof.hex()])
                break
        else:
            raise ValueError(f"unresolved pattern: {code} {low} {high}")
    return json.dumps(records, separators=(",", ":")).encode("ascii")+b"\n"


def audit(blob, items):
    records = json.loads(blob)
    nodes = leaves = 0
    distribution = {}
    for (code, low, high), entry in zip(items, records, strict=True):
        require(entry[:3] == [code, list(low), list(high)], "wrong incidence pattern")
        sign, body = entry[3:]
        masks = (low, high)[sign]
        counts = verify_side(7, decode(code, 7), sign, masks, bytes.fromhex(body))
        nodes += counts[0]
        leaves += counts[1]
        distribution[len(masks)] = distribution.get(len(masks), 0)+1
    print("Checked", len(records), "patterns", sorted(distribution.items()),
          nodes, "nodes", leaves, "leaves", flush=True)
    return nodes, leaves


if __name__ == "__main__":
    source = json.loads(Path(sys.argv[1]).read_text())
    blob = encode(source)
    audit(blob, source)
    with Path(sys.argv[2]).open("xb") as dst:
        dst.write(lzma.compress(blob, preset=4))
