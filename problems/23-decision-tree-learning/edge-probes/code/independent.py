"""Read the fully expanded witness without importing any generator."""
import gzip
import json
from itertools import combinations
from pathlib import Path

WITNESS = Path(__file__).with_name("example.json.gz")
DIM = 43
MASS = 1 << DIM
N = 16384


def require(ok, why):
    if not ok:
        raise ValueError(why)


def patterns(G):
    """Independent formula on the first 20 bits. A 1 comparison picks right."""
    out = []
    for i in range(4):
        if (G >> i) & 1:
            continue
        for j in (0, 1):
            owner = int(i == 0)
            bits = {a: owner for a in range(4) if a != i}
            for pos, (a, b) in enumerate(combinations(range(4), 2), start=4):
                if i in (a, b):
                    bits[pos] = int(i == a)
            bits.update({10: 1-owner, 11: owner, 12+owner: j,
                         14: 1-j, 15: j, 16+2*j: i % 2, 17+2*j: i//2})
            fixed = sum(1 << col for col in bits)
            ones = sum(v << col for col, v in bits.items())
            require(fixed.bit_count() == 13, "term width")
            out.append((fixed, ones))
    for (u, x), (v, y) in combinations(out, 2):
        require((x ^ y) & u & v, "overlapping terms")
    return out


def count(root, terms):
    """Count target disagreements over all inputs by cube intersections."""
    leaves = covered = wrong = depth = 0
    todo = [(root, 0, 0)]
    while todo:
        t, pins, ones = todo.pop()
        if type(t) is list:
            require(len(t) == 3, "node")
            j, left, right = t
            require(type(j) is int and 0 <= j < DIM, "coordinate")
            bit = 1 << j
            require(not pins & bit, "unreachable descendant in this witness")
            todo.append((left, pins | bit, ones))
            todo.append((right, pins | bit, ones | bit))
            continue
        require(type(t) is int and t in (0, 1), "leaf label")
        require(pins & (1 << 20), "sign unread")
        leaves += 1
        depth = max(depth, pins.bit_count())
        size = MASS >> pins.bit_count()
        covered += size
        active = sum(MASS >> (pins | s).bit_count() for s, word in terms
                     if not (ones ^ word) & s & pins)
        require(active <= size, "double-counted flips")
        wrong += active if t == (ones >> 20 & 1) else size-active
    require(covered == MASS, "partition")
    return leaves, depth, wrong


def extract(root, graph):
    """Find a checked assignment using just a zero path and graph access."""
    tests = [i for i in range(4) if not (graph >> i) & 1]
    comparisons = list(combinations(range(4), 2))
    pending = [(root, {})]
    while pending:
        t, fixed = pending.pop()
        if type(t) is list:
            j, left, right = t
            if j != 20:
                pending.append((right, {**fixed, j: 1}))
            pending.append((left, {**fixed, j: 0}))
            continue
        if t or len(fixed)-1 > 36:
            continue
        paid = set(range(4)).intersection(fixed)
        for j, (u, v) in enumerate(comparisons, 4):
            if j in fixed:
                paid.add(u if fixed[j] else v)
        for j in (10, 11, 12, 13):
            if j in fixed:
                paid.add(j & 1)
        if any(all(v == i for v in paid) for i in tests):
            continue
        for word in sorted(paid):
            if (graph >> word) & 1:
                # Bit 20 is fixed separately by the sign restriction.
                return dict(clique=[word//2, word % 2], rows=sorted(paid),
                            pins=sum(1 << j for j in fixed),
                            ones=sum(bit << j for j, bit in fixed.items()))
    return None


def replay(cert):
    require((cert["n"], cert["s"], cert["epsilon"]) == (N, N, [1, N]), "parameters")
    G = cert["edges"]
    require(G == 4, "specified graph")
    active = patterns(G)
    # The learner chooses the next symbol according to the previous
    # unsigned response. It asks each point twice.
    previous, inferred = 0, 0
    remaining = [0, 1, 2, 3]
    log = cert["queries"]
    require(len(log) == 8, "dialogue length")
    for j in range(0, 8, 2):
        i = remaining.pop(-1 if previous else 0)
        x, y = log[j]
        require(log[j] == log[j+1] and 0 <= x < 1 << N, "query pair")
        _, query_core = patterns(15 ^ (1 << i))[previous]
        require(x == (query_core | previous << 20), "adaptive query")
        raw = any((x & s) == word for s, word in active)
        require((int(raw) ^ previous) == y, "wrong membership answer")
        previous ^= y
        if not previous:
            inferred |= 1 << i
    require(inferred == G, "failed reconstruction")
    truth = count(cert["promise"], active)
    result = count(cert["return"], active)
    require(truth[0] <= N and truth[1] <= 14 and truth[2] == 0, "promise")
    require(result[0] > N and result[0] <= N*N, "weak leaf count")
    require(result[2]*N == MASS, "uniform boundary")
    found = extract(cert["return"], inferred)
    require(found is not None and found["clique"] == cert["clique"], "decoded witness")
    return dict(promise=list(truth), returned=list(result), queries=len(log), path=found,
                denominator=MASS, ignored=N-DIM)


def controls(cert):
    # Restore each changed field even if the check that consumes it fails.
    rejected = 0
    at = cert["return"]
    reach = ["return"]
    while type(at) is list:
        reach.append(1)
        at = at[1]
    for path, value in [(("epsilon", 1), 16385), (("queries", 1, 1), 0),
                        (("clique", 1), 1), (("promise", 0), 43),
                        (("return",), 0), (tuple(reach), 1-at)]:
        item = cert
        for key in path[:-1]:
            item = item[key]
        key = path[-1]
        old = item[key]
        require(old != value, "unchanged mutation")
        item[key] = value
        try:
            replay(cert)
        except ValueError:
            rejected += 1
        else:
            raise ValueError(f"accepted corruption at {path}")
        finally:
            item[key] = old
    return rejected


def check():
    with gzip.open(WITNESS, "rt", encoding="utf8") as stream:
        cert = json.load(stream)
    stats = replay(cert)
    require(extract(cert["return"], 0) is None, "accepted on empty graph")
    stats["negative_controls"] = controls(cert)
    return stats


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
