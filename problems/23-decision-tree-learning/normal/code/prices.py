"""Exact replay of the weighted prime theorem with base a+2.

Use a small Boolean truth table on conjunctions of disjoint blocks.
A positive pin on a block expands to all its coordinates, and a
negative pin to one coordinate, in as many ways as the block size.
The script checks this correspondence separately by brute force.
The asymmetric examples force a path update and a second charge.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import json
from math import prod
from pathlib import Path
import sys

from charge import anf, bits, primes, require, table


def p(r):
    return F(8, max(16, 6*r+1))


def calibration():
    tiny = []
    for r in range(4097):
        require(p(r) <= 2*p(r+2), "cost bisection")
        require(p(r) <= p(r+2)+p(r+5), "small rank increase")
        require(p(r) <= p(r+4)+p(r+6)+p(r+8), "large rank increase")
        require(2*p(r+2) >= p(max(0, r-1)), "two pins")
        require(3*r*p(r) <= 4, "coefficient price")
        tiny.append(p(r+2)+p(r+5)-p(r))
    require(min(tiny) == F(8, 28861) and tiny[3] == min(tiny), "tight margin")
    return dict(through=4096, least_slack=str(min(tiny)))


def complement_z(f, h, n):
    """Complement z_i when the coefficient immediately below the top
    has a constant term. This case only occurs for singleton blocks.
    """
    B = (1 << h)-1
    c = set(anf(n, f))
    flip = sum(i for i in bits(B) if B ^ i in c)
    return sum(1 << x for x in range(1 << n) if f >> (x ^ flip) & 1)


def expand_test():
    count = 0
    for g in range(1, 4):
        for sizes in product(range(1, 4), repeat=g):
            groups = [((1 << n)-1) << sum(sizes[:j]) for j, n in enumerate(sizes)]
            if sum(sizes) > 6:
                continue
            for f in range(1 << (1 << g)):
                t = 0
                for x in range(1 << sum(sizes)):
                    state = sum(1 << i for i, m in enumerate(groups) if x & m == m)
                    t |= ((f >> state) & 1) << x
                direct = Counter(s.bit_count() for s, _ in primes(sum(sizes), t))
                lifted = Counter()
                for s, x in primes(g, f):
                    modes = [(n, 1) if x >> i & 1 else (1, n)
                             for i, n in enumerate(sizes) if s >> i & 1]
                    lifted[sum(w for w, _ in modes)] += prod(c for _, c in modes)
                require(lifted == direct, "AND substitution")
                count += 1
    return count


def analyze(sizes, outside, f):
    """Every term in this table must contain whole blocks of z bits."""
    h, n = len(sizes), len(sizes)+outside
    B = (1 << h)-1
    d = sum(sizes)
    require(min(sizes) > 0 and d >= 3, "positive block sizes and rank range")
    full = list(anf(n, f))
    require(B in full, "specified leading term")
    Fout = (1 << (1 << outside))-1

    def add(vec, m, value):
        vec[m] = vec.get(m, 0) ^ value

    # An omitted block names all its constituent indices.  Keep one
    # extra flag to record the single active coordinate of a pair.
    def width(v):
        return sum(z for i, z in enumerate(sizes) if v >> i & 1)

    cs = {}
    for term in full:
        m = B & ~term
        require((term >> h).bit_count() <= width(m), "exterior degree bound")
        add(cs, m, table(outside, [term >> h]))
    require(cs[0] == Fout, "constant leading coefficient")
    for u in cs:
        if width(u) == 1:
            require(not cs[u] & 1, "singleton origin")
    degree = {u: max([0]+[v.bit_count() for v in anf(outside, c)])
              for u, c in cs.items()}
    chosen = []
    rank = []
    for i in range(h):
        options = [u for u, c in cs.items() if c and u >> i & 1]
        v = min(options, key=lambda u: (width(u), degree[u]), default=B)
        rank.append(width(v))
        chosen.append(v)

    loss, term = {}, {}
    for i, j in product(range(h), repeat=2):
        if i == j:
            continue
        restricted = {}
        for u, c in cs.items():
            if u >> i & 1:
                if sizes[j] == 1:
                    key = (u | 1 << j, 0)
                else:
                    key = (u, 0 if u >> j & 1 else 1)
                add(restricted, key, c)
        terms = [(width(t)+e, v) for (t, e), v in restricted.items() if v]
        loss[i, j], term[i, j] = min(terms, default=(d, 0))
        require(rank[j] < rank[i]+2 or loss[i, j] <= rank[i]+1,
                "jump bound")
    for i, j, k in product(range(h), repeat=3):
        if len({i, j, k}) == 3:
            require(loss[i, k]+1 >= min(loss[i, j], loss[j, k]), "split")

    edges = [(i, j) for i, j in loss if rank[j] <= rank[i]+1]
    price = [p(r) for r in rank]
    history = [price[:]]
    # A shortest path never needs to visit a symmetry class twice.
    for _ in range(h):
        prev = price[:]
        for i, j in edges:
            price[j] = max(price[j], prev[i]-p(loss[i, j]+1))
        history.append(price[:])
    require(history[-1] == history[-2], "price convergence")
    for i, r in enumerate(rank):
        if r == d:
            price[i] = p(d)
        require(p(r) <= price[i] <= p(r-1), "path price interval")
        if r < d:
            require(degree[chosen[i]]*price[i] <= F(4, 3), "high price witness")
    for i, j in edges:
        require(price[i]-price[j] <= p(loss[i, j]+1), "edge inequality")
    counts = Counter()
    q = d+2
    mass = F()
    paid = F()
    for pins, val in primes(n, f):
        ext = [e for e in range(1 << outside) if e & (pins >> h) == val >> h]

        def forces(poly, bit=0):
            return all((poly >> e) & 1 == bit for e in ext)

        zero = [i for i in range(h) if (pins & ~val) >> i & 1]
        one = [i for i in range(h) if val >> i & 1]
        length = len(zero) + sum(sizes[i] for i in one) + (pins >> h).bit_count()
        copies = prod(sizes[i] for i in zero)
        weight = F(copies, q**length)

        def charge(b):
            plain = F()
            first = F()
            second = F()
            for i in zero:
                plain += 1 if rank[i] == d else 1-b[i]
                if rank[i] < d and forces(cs[chosen[i]]):
                    first += b[i]
            for i in one:
                plain += b[i]*sizes[i]
                if rank[i] == 1 and forces(cs[chosen[i]], 1):
                    first += b[i]*sizes[i]
            for i, j in product(zero, one):
                if ((i, j) in edges and b[i] > b[j]
                        and (loss[i, j] == d or forces(term[i, j]))):
                    second += (b[i]-b[j])*sizes[j]
            return plain, first, second

        a, b, c = charge(price)
        require(a+b+c >= 1, ("underpayment", pins, val, a, b, c))
        if a+c < 1:
            counts["needs_first"] += copies
        if a+b < 1:
            counts["needs_second"] += copies
        counts["primes"] += copies
        mass += weight
        paid += weight*(a+b+c)

    require(mass <= paid <= F(3*d+4, 3*q)+F(2*(d-1), 3*q*q) <= 1,
            "full sum")
    return dict(d=d, rank=rank, price=list(map(str, price)),
                changes=sum(a != b for a, b in zip(history, history[1:])),
                counts=counts)


def fixture(sizes, y, terms):
    h = len(sizes)
    B = (1 << h)-1
    return analyze(sizes, y, table(h+y, [(B ^ m) | (out << h) for m, out in terms]))


def replay():
    # Each pair specifies an omitted block mask and an outside monomial.
    # Missing mask 3 omits the first two singleton blocks.
    tests = [
        fixture([1, 1, 1, 29], 2, [(0, 0), (3, 3), (7, 3)]),
        fixture([1, 1, 1, 1, 37], 1, [(0, 0), (3, 0), (7, 0), (23, 1)]),
        fixture([1, 1, 1, 1, 16, 492], 0,
                [(0, 0), (3, 0), (7, 0), (11, 0), (15, 0),
                 (19, 0), (23, 0), (31, 0)]),
        fixture([1, 1, 1, 8], 2, [(0, 0), (1, 1), (2, 2)]),
    ]
    require(tests[0]["counts"]["needs_first"] > 0, "exterior specialization")
    require(all(t["counts"]["needs_second"] for t in tests[:2]), "ordered pair cases")
    require(tests[2]["changes"] >= 2, "propagated price needs a second pass")
    # For three independent leading bits and two external bits, enumerate
    # every admissible tuple of three linear singleton coefficients. Then
    # vary a second-order coefficient through every Boolean function.
    tried = claims = 0
    for a, b, c, g in product(range(4), range(4), range(4), range(16)):
        terms = [7]
        for i, value in enumerate((a, b, c)):
            terms.extend((7 ^ (1 << i)) | (j << 3) for j in bits(value))
        terms.extend(4 | (j << 3) for j in anf(2, g))
        row = analyze([1, 1, 1], 2, complement_z(table(5, terms), 3, 5))
        tried += 1
        claims += row["counts"]["primes"]
    return dict(calibration=calibration(), substitution=expand_test(),
                exhaustive_coefficients=tried, prime_checks=claims, fixtures=tests)


if __name__ == "__main__":
    out = Path(__file__).with_suffix(".json")
    result = replay()
    data = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    require(out.read_text() == data, "stale price certificate")
    print(data, end="")
