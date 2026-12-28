"""A concrete instance of the graph gap in the uniform-input paper.

The first row pair has 512 x 512 possible edges, in the order below.
No large graph file or numerical probability routine is needed.
"""
import argparse
import json
from pathlib import Path
from uniform import require

N = 1 << 18
W = 16
P = N // 4
T = (N + P) // 2
Q = T + P
# Each field element is u + v*t encoded as u + 2v, with t^2=t+1.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def dot(a, x):
    out = 0
    for _ in range(8):
        out ^= MUL[a & 3][x & 3]
        a >>= 2
        x >>= 2
    return out


def field_check():
    """Check the multiplication table and all coefficient differences."""
    for a in range(4):
        require(MUL[a][1] == a, "identity")
        for b in range(4):
            require(MUL[a][b] == MUL[b][a], "symmetry")
            for c in range(4):
                require(MUL[a][b ^ c] == MUL[a][b] ^ MUL[a][c], "additivity")
                require(MUL[a][MUL[b][c]] == MUL[MUL[a][b]][c], "associativity")
    masks = range(1 << W)
    for diff in range(1, len(masks)):
        offset = ((diff & -diff).bit_length() - 1) // 2
        require({dot(k << (2*offset), diff) for k in range(4)} == set(range(4)),
                "one coefficient spans the field")
    # For each nonzero difference and each choice of the other seven
    # field coordinates exactly one of the four completions gives zero.
    common = 4**7
    require(common == N//16, "intersection")
    # For nine sets, total incidences squared divided by the second moment
    # gives union size at least 3N/4. A set of >P bits cannot miss all nine.
    incidences = 9*P
    squares = incidences + 9*8*common
    require(incidences**2 == (N-P)*squares, "nine masks cover three quarters")
    return common


def bit_probe(x, y, z):
    """Compute one label without the promise of a planted clique.

    Bit positions in the integer y start at zero. Exactly one candidate
    edge per row of the code is checked in the preliminary pass.
    """
    require(0 <= x < 2**W and 0 <= y < 2**N and z in (0, 1), "input range")
    data = y.to_bytes(N//8, "little")
    probes = 0

    def query(position):
        nonlocal probes
        probes += 1
        return (data[position//8] >> (position % 8)) & 1

    state = x.bit_count() % 2
    if state:
        for a in range(P):
            if query(4*a+dot(a, x)):
                state = 0
                break
    start = probes
    for pos in range(N):
        if (pos+1) % 2 == state:
            continue
        if probes-start == T:
            state = 0
            break
        state ^= query(pos)
    require(probes <= Q, "probe budget")
    return state ^ z, probes


def bits4mask(x):
    """Construct the actual incidence vector using a byte buffer."""
    data = bytearray(N // 8)
    for a in range(P):
        j = 4*a + dot(a, x)
        data[j//8] |= 1 << (j % 8)
    return int.from_bytes(data, "little")


def minimum_bound(variables):
    # Every leaf omitting a variable makes an error on exactly half
    # its inputs, so at least one third need separate leaves.
    return (2**variables + 2)//3


def prefix_size(exceptions):
    internal = set()
    for length in range(W):
        internal.update((length, entry >> (W-length)) for entry in exceptions)
    return 2*(len(internal)+1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate grid512.json")
    args = parser.parse_args()
    common = field_check()
    witness = [1, 2, 7, 35]
    masks = [bits4mask(x) for x in witness]
    for i, m in enumerate(masks):
        require(m.bit_count() == P, "density")
        for n in masks[:i]:
            require((n & m).bit_count() == common, "pair intersection")

    # All-positive graph, a singleton, the zero graph, and an input
    # with P+1 edges on which the two starting states differ.
    # Throughout, y denotes the first pair of rows. Any nonempty y
    # extends to a yes graph by adding all other row-pair edges.
    maximum = 0
    for y, base, alternate in [(0, 0, 1), (1, 1, 1), ((1 << N)-1, 0, 0),
                               ((1 << (P+1))-1, 0, 1)]:
        for x in (0, *witness):
            for z in (0, 1):
                yhat, cost = bit_probe(x, y, z)
                maximum = max(maximum, cost)
                selected = x.bit_count() % 2 and (y & masks[witness.index(x)]) == 0
                require(yhat == z ^ (alternate if selected else base), "signed prediction")
    # A first-row-pair input with exactly one exceptional string. Place
    # two consecutive ones in each of the first P/2 rows a, with the
    # opposite high bit from dot(a,1). Then add one final odd position.
    # Positions for counting colors start at 1, integer bit offsets at 0.
    data = bytearray(N // 8)
    for a in range(P // 2):
        shift = 4*a + ((a & 2) ^ 2)
        data[shift//8] |= 3 << (shift % 8)
    data[(2*P)//8] |= 4
    y = int.from_bytes(data, "little")
    require(y.bit_count() == P+1, "first divergent weight")
    require(y & masks[0] == 0, "mask for 1 is missed")
    # For every other index give just one present position in its mask.
    # For a difference in a low digit choose a row supported on it, so
    # that the high component of the product changes. If only the last
    # digit differs, rows 4^7 and 2*4^7 suffice.
    for x in range(1 << W):
        if x == 1:
            continue
        delta = x ^ 1
        digit = ((delta & -delta).bit_length()-1) // 2
        candidates = (k << (2*digit) for k in (1, 2, 3))
        def present(a):
            offset = 4*a + dot(a, x)
            return (data[offset//8] >> (offset % 8)) & 1
        require(any(present(a) for a in candidates), "explicit hitting row")

    # H0 and H1 need T+1 and T reads respectively before capping.
    # Every selected odd position is followed by a selected even one
    # in its pair, except for the final odd position.
    for z in (0, 1):
        for x in (0, *witness, 1 + 4**7):
            label, spent = bit_probe(x, y, z)
            require(label == z ^ int(x == 1), "unique exception")
            maximum = max(maximum, spent)
    require(maximum == Q, "attained probe cap")
    limit = 2 * (1 + 8*W)
    require(prefix_size([1]) == 34, "single exception trie")
    # Write the actual signed tree in memory, then run it on every input.
    tree = (W, 1, 0)
    for k in reversed(range(W)):
        other = (W, 0, 1)
        children = (other, tree) if k == W-1 else (tree, other)
        tree = (k, *children)

    def leaves(t):
        return 1 if isinstance(t, int) else leaves(t[1]) + leaves(t[2])

    require(leaves(tree) == 34, "tree leaves")
    for x in range(1 << W):
        for z in (0, 1):
            t = tree
            while not isinstance(t, int):
                b = z if t[0] == W else ((x >> (W-1-t[0])) & 1)
                t = t[b+1]
            require(t == z ^ int(x == 1), "tree label")

    out = {"h": 512, "edges_in_pair": N, "bits": W+1, "mask_size": P,
           "maximum_probes": maximum, "common_positions": common,
           "nonzero_differences": 4**8-1, "yes_leaves_at_most": limit,
           "empty_leaves_at_least": minimum_bound(W+1),
           "present_edges": y.bit_count(), "only_exception": 1,
           "fixed_tree_leaves": leaves(tree), "inputs_checked": 2**(W+1)}
    record = json.dumps(out, indent=2, sort_keys=True) + "\n"
    path = Path(__file__).with_suffix(".json")
    if args.write:
        path.write_text(record, encoding="utf-8")
    require(record == path.read_text(encoding="utf-8"), "saved grid values")
    print(record, end="")


if __name__ == "__main__":
    main()
