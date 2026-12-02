"""Check the marked strip reduction and four-edge fillings of a-edge records."""
from hashlib import sha256
from pathlib import Path
from runpy import run_path
from subprocess import check_output
import sys

from edge_budget import primal_facets
from minimum_seed import covers, fillings
from verify import HERE, check


# SHA-256 on the uncompressed planar_code bytes.
CATALOGUE = {
    16: (1, "d184abc75bd7d3a57596bc259cd68987041f6afd9fa1a7f3c08e86b33d075098"),
    18: (1, "2181020fea52dcd4079ca22e4434f1f0b81859d0418364b1a170c06803e03037"),
    20: (4, "5392b4503a4dcab5ac04b83cb0e08443fedf477883de90fadcd94bcaed2c00f3"),
    22: (13, "37b6692229013358417886c24c2e48148f4216f8c21bbb09c0c9cf109c6d4626"),
    24: (58, "26c3d690aa9f6e4144702e4fa66e45761de6e4cbd162d7d9433250308767f29b"),
    26: (279, "1ea5b61016714e9be0fee628bcd486fdcdd9c72e68798eea3b828b9f1883fe90"),
    28: (1406, "0d4872641bdf9b2d916ca769cfbfc644b0fb554c376f3e7ca0527fe878828e17"),
    30: (7525, "9aea1f18b751883572a918ede21b18a8fc2e91a920d539712acbf0cb0fbb01be"),
    32: (40659, "51c4630c454e4fa0a71534d14a184925c307a9c536a8de643d5fe997f6b2dde6"),
    34: (225731, "589767305555701bdaf7323c5cdafcb3c2c341927e5d028f45a9b1cb31721566"),
}


def strip_check():
    ports = run_path(str(HERE.parent / "factors/tree-ports.py"))
    one, series = ports["EMPTY"], ports["series"]
    two = series(one, one)
    three = series(one, two)
    check(three == series(two, one) and series(three, one) == series(one, three) == two,
          "length periodicity failed")
    words = [None, one, two, three]

    def signature(left, right, mark):
        state = one - ports["TAGS"][mark]
        if left:
            state = series(words[left], state)
        if right:
            state = series(state, words[right])
        return state

    for left in range(4):
        for right in range(4):
            original = left + 1 + right
            if original == 1:
                continue
            for mark in ([4,1,3] if right else [4]):
                desired = signature(left, right, mark)
                check(any(signature(j, k-1-j, kind) <= desired
                          for k in range(2, min(original,4)+1) for j in range(k)
                          for kind in range(5)), "missing marked replacement")
    print("Marked strip signatures reduce to at most four columns.", flush=True)


def has_bridge(cells):
    neighbors = [{j for j,t in enumerate(cells) if len(set(c) & set(t)) == 3}
                 for c in cells]
    # For each unoriented adjacency, delete it and test reachability of its
    # two ends. Any certificate of disconnection excludes a bridgeless mesh.
    for i,row in enumerate(neighbors):
        for j in row:
            if j <= i:
                continue
            seen, stack = {i}, [i]
            while stack:
                v = stack.pop()
                for w in neighbors[v] - seen:
                    if v == i and w == j:
                        continue
                    seen.add(w)
                    stack.append(w)
            if j not in seen:
                return True
    return False


def examine(order, path, forbidden):
    data = path.read_bytes()
    records, digest = CATALOGUE[order]
    length = 1 + 4*order
    header = b">>planar_code<<"
    check(sha256(data).hexdigest() == digest and data.startswith(header) and
          len(data) == len(header) + records*length, "catalogue digest or format")
    with_filling = 0
    num_chains = 0
    for record in forbidden:
        check(1 <= record <= records, "record index out of bounds")
        offset = len(header) + (record-1)*length
        check(data[offset] == order, "wrong graph order")
        rows = [data[offset+1+4*i:offset+5+4*i] for i in range(order)]
        check(all(row[-1] == 0 for row in rows), "wrong planar_code separator")
        rotation = [tuple(v-1 for v in row[:3]) for row in rows]
        facets, _ = primal_facets(rotation)
        chains = {cells for additions in covers(facets, 4)
                  for cells in fillings(facets, additions)[1]}
        if chains:
            with_filling += 1
        for cells in chains:
            check(has_bridge(cells), f"bridgeless candidate {order}/{record}")
        num_chains += len(chains)
    print(order, records, len(forbidden), with_filling, num_chains, flush=True)


if __name__ == "__main__":
    strip_check()
    for order in map(int, sys.argv[3:] or CATALOGUE):
        path = Path(sys.argv[1]) / f"planarcubic_aedge_{order}.pc"
        forbidden = list(map(int, check_output([sys.argv[2], str(path)]).split()))
        examine(order, path, forbidden)
