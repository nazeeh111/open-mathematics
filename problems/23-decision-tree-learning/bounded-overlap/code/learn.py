"""Learn a Boolean function of a hidden list of terms with bounded overlap.

Coordinates are numbered from zero. An input is a nonnegative integer below
2**n. The oracle accepts one such integer and returns one bit. The learner
only gets n, w, t, the oracle and a source of random bits. No terms, number
of terms, readout, sample labels, or polynomial are passed to it.

This implements the random mixed-difference algorithm. It is intended for
small w*t. The deterministic Walsh alternative is described in the paper.
"""
from hashlib import sha256
from pathlib import Path
from random import Random, SystemRandom
import json
import sys


def require(p, *where):
    if not p:
        raise ArithmeticError(where)


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask -= b


def subsets(mask):
    a = mask
    while True:
        yield a
        if not a:
            break
        a = (a-1) & mask


def learn(n, w, t, oracle, rng=None):
    """Return an explicit tree in preorder, plus the number of queries.

    Node (i, low, high) branches on coordinate i, with child indices into
    the returned array. Node (-1, label, label) is a leaf. The depth limit
    applies on every random tape. Use the default independent random source
    for the probability guarantee. Tests pass reproducible pseudorandom bits.
    """
    if min(n, t) < 0 or w < 1:
        raise ValueError("nonnegative dimension and overlap, positive width")
    if rng is None:
        rng = SystemRandom()
    d, budget = min(n, t*w), min(n, t*w*w)
    # A common table hits every nonzero difference of every restriction.
    sample = [rng.getrandbits(n) for _ in range((2*n+n*d+2) << d)]
    queries = 0

    def ask(x):
        nonlocal queries
        queries += 1
        ans = oracle(x)
        if ans not in (0, 1):
            raise ValueError("expected Boolean label")
        return int(ans)

    def block(pins, ones):
        B = 0
        while B.bit_count() < d:
            for i in bits(((1 << n)-1) ^ (pins | B)):
                C = B | i
                # No doubling of values already pinned.
                for base in dict.fromkeys((x & ~(pins | C)) | ones for x in sample):
                    z = 0
                    for a in subsets(C):
                        z ^= ask(base | a)
                    if z:
                        break
                else:
                    continue
                B = C
                break
            else:
                break
        return B

    tree = []
    todo = [(None, 0, 0, 0, 0)]
    while todo:
        parent, side, pins, ones, remaining = todo.pop()
        if parent is not None:
            tree[parent][side] = len(tree)
        if not remaining and pins.bit_count() < budget:
            new = block(pins, ones)
            if (pins | new).bit_count() <= budget:
                remaining = new
        if remaining:
            i = remaining & -remaining
            ref = len(tree)
            tree.append([i.bit_length()-1, None, None])
            todo.append((ref, 2, pins | i, ones | i, remaining ^ i))
            todo.append((ref, 1, pins | i, ones, remaining ^ i))
        else:
            v = ask(ones)
            tree.append([-1, v, v])
    return [tuple(node) for node in tree], queries


def run(tree, x):
    u = 0
    while True:
        i, a, b = tree[u]
        if i == -1:
            return a
        u = b if (x >> i) & 1 else a


def audit_tree(n, tree, budget):
    seen = set()
    todo = [(0, 0)]
    height = leaves = 0
    while todo:
        u, used = todo.pop()
        require(0 <= u < len(tree) and u not in seen, "tree shape", u)
        seen.add(u)
        i, a, b = tree[u]
        if i == -1:
            require(a == b and a in (0, 1), "leaf")
            height = max(height, used.bit_count())
            leaves += 1
            continue
        require(0 <= i < n and not used & (1 << i), "fresh query", i)
        for v in (a, b):
            todo.append((v, used | (1 << i)))
    require(height <= budget and leaves <= 2**height, "depth and leaves")
    require(len(seen) == len(tree) == 2*leaves-1, "full reachable tree")
    return height, leaves


def check_examples():
    # (pins, ones). Readout sees the full set of active term indices.
    tests = [
        (0, 1, [], lambda s: True),
        (4, 2, [(3, 1), (6, 6), (12, 8)], bool),
        (6, 2, [(3, 1), (6, 2), (5, 4), (24, 24), (48, 0)],
         lambda s: len(s) & 1),
        (5, 2, [(3, 0), (3, 3), (12, 4), (24, 24)],
         lambda s: 0 in s or (1 in s and 2 in s) or s == {3}),
        (9, 3, [(7, 1), (7, 2), (7, 4), (56, 16), (112, 96), (416, 160)],
         lambda s: (1 in s) ^ (len(s) > 1)),
        (4, 2, [(3, 3), (12, 12)], lambda s: len(s) == 2),
    ]
    rows = []
    for k, (n, w, rules, readout) in enumerate(tests):
        X = range(1 << n)
        fired = [{j for j, (p, a) in enumerate(rules) if x & p == a} for x in X]
        t = max(map(len, fired))
        target = tuple(int(readout(s)) for s in fired)
        trace = sha256()

        def label(x):
            require(0 <= x < 1 << n, "query outside cube")
            trace.update(f"{x}/{target[x]} ".encode())
            return target[x]

        tree, calls = learn(n, w, t, label, Random(2371+k))
        depth, leaves = audit_tree(n, tree, t*w*w)
        require(all(run(tree, x) == target[x] for x in X), "incorrect tree", k)
        d = min(n, t*w)
        sample = (2*n+n*d+2) << d
        cap = (2**d*n*sample*2+1)*2**(2*min(n, t*w*w))
        require(calls <= cap, "query budget")
        rows.append(dict(n=n, w=w, t=t, height=depth, leaves=leaves, queries=calls,
                         trace=trace.hexdigest(), tree=tree))
    return rows


def save(report, name, args):
    dest = Path(__file__).with_name(name)
    data = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args == ["--write"]:
        dest.write_text(data, encoding="utf-8")
    elif args:
        raise SystemExit("expected no arguments or --write")
    require(dest.read_text(encoding="utf-8") == data, "stale certificate", name)
    print(name, sha256(data.encode()).hexdigest())


if __name__ == "__main__":
    save(check_examples(), "learn.json", sys.argv[1:])
