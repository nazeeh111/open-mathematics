"""Exact finite tests for overlapping normal forms. Python 3.10+, stdlib only.

No asymptotic constants are inferred from the small SAT fixture. The test
constructs the output forms using its witness. The extractor sees only
the public instance, the representation, the polarity and the size cap.
"""
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "direct" / "code"))
from extraction import decode, zero_paths
from local_tests import violated
from pointers import bits, run, size
from test_interface import complement, fixture
from replay import small


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def submasks(mask):
    t = mask
    while True:
        yield t
        if not t:
            return
        t = (t-1) & mask


def weights(probs):
    """Unnormalized product weights and exact sensitive-coordinate costs."""
    mult = []
    for x in range(1 << len(probs)):
        p = 1
        for j, (a, b) in enumerate(probs):
            p *= a if x >> j & 1 else b-a
        mult.append(p)
    return mult


def cases(d):
    grid = range(1 << d)
    full = (1 << (1 << d))-1
    cubes = [sum(1 << x for x in grid if x & m == v)
             for m in grid for v in submasks(m)]
    laws = [[(1, 2)]*d, [(1, 3)]*d, [(3, 4)]*d,
            [(1, 4), (2, 3), (1, 2)][:d]]
    measures = [weights(p) for p in laws]
    mass = [[sum(mu[x] for x in bits(s)) for s in range(full+1)] for mu in measures]
    count = mixed = equality = tight = witnesses = 0
    for f in range(full+1):
        boundary = {}
        for y in bits(f):
            sensitive = sum(1 << j for j in range(d) if not f >> (y ^ (1 << j)) & 1)
            boundary[y] = sum(1 << (y ^ t) for t in submasks(sensitive))
            check(boundary[y].bit_count() == 1 << sensitive.bit_count(), "local volume")
        for errors in submasks(f):
            count += 1
            eligible = [cube for cube in cubes if cube & f and not cube & (f ^ errors)]
            union = 0
            for c in eligible:
                mixed += int(bool(c & union))
                union |= c
            total = 0
            for y in bits(errors):
                total |= boundary[y]
            check(not union & ~total, "nearest endpoint")
            for x in bits(union):
                neighbors = [y for y in bits(errors) if boundary[y] >> x & 1]
                check(neighbors, "missing witness")
                witnesses += 1
            for table in mass:
                bound = sum(table[boundary[y]] for y in bits(errors))
                check(table[union] <= bound, "weighted union")
            if union:
                equality += int(union.bit_count() == sum(boundary[y].bit_count()
                                                          for y in bits(errors)))
                tight += int(union.bit_count() == (1 << d)*errors.bit_count())
    check(count == 3**len(grid) and tight == len(grid), "exhaustion and sharpness")
    # A point mass at the all-zero input attains the biased bound.
    prob = Fraction(mass[2][-1], mass[2][1])
    check(prob == 4**d, "corner bias")
    return dict(bits=d, cases=count, laws=len(mass), sharp=tight,
                equal_nonempty=equality, witnesses=witnesses, overlaps=mixed)


def syntax(n, literals):
    """Patterns represent conjunctions (or the falsifying bits of a clause)."""
    mask = word = 0
    for i, v in literals:
        if not 0 <= i < n or v not in (0, 1):
            raise ValueError("invalid pattern")
        flag = 1 << i
        if flag & mask and (word >> i & 1) != v:
            return None
        mask |= flag
        word |= v << i
    return mask, word


def extract(raw, b, forms, n, cap):
    z = 1 << raw.dim
    keep = z-1
    for mask, word in forms:
        if word & ~mask or mask < 0 or mask >> n or b not in (0, 1):
            return None
        if mask & z and int(bool(word & z)) != b:
            continue
        if (mask & ~z).bit_count() > cap:
            continue
        charge = raw.charge(mask & keep, word & keep)
        check(len(charge) <= cap, "too many charged rows")
        if not raw.cover.missed(charge):
            return charge
    return None


def truth(dim, terms):
    """Parallel evaluation on all unpadded strings including the selector."""
    all_points = (1 << (1 << dim))-1
    cols = []
    for j in range(dim):
        step = 1 << j
        cols.append((all_points // ((1 << step)+1)) << step)
    union = 0
    for mask, word in terms:
        fiber = all_points
        for j in bits(mask):
            fiber &= cols[j] if word >> j & 1 else ~cols[j]
        union |= fiber
    return union

def polars():
    ins, raw, target, _, _, n = fixture()
    d = raw.dim+1
    k = n.bit_length()-1
    check(n == 1 << k and size(target) <= n and d+k < n, "promise")
    ref = 0
    for x in range(1 << d):
        label = int(bool(raw.direct(x))) ^ (x >> raw.dim & 1)
        check(label == raw.balanced(x) == run(target, x), "pointwise labels")
        ref |= label << x
    check(ref.bit_count() == 1 << (d-1), "balance")
    results = []
    for b in (0, 1):
        leaves = list(zero_paths(complement(target) if b else target, n, d))
        universe = (1 << (1 << d))-1
        check(truth(d, leaves) == (ref if b else ref ^ universe), "leaf polarities")
        # Make a real, impure, overlapping term using k-1 padding bits.
        # This increases the mass predicted b by exactly 1/n. The second
        # new term overlaps it and all added duplicates are redundant.
        padding = ((1 << (k-1))-1) << d
        forms = [(padding, 0), (padding | (1 << (n-1)), 0)] + leaves + leaves
        cap = max(k+1, (8*len(forms)-1).bit_length())
        check(8*len(forms) <= 1 << cap and (8 << raw.width) <= n, "size or error cap")
        check(forms[0][0].bit_count() <= cap and forms[0][0] & ((1 << d)-1) == 0,
              "impure short term")
        err = Fraction((1 << d)-truth(d, leaves).bit_count(),
                       (1 << d)*(1 << padding.bit_count()))
        check(err == Fraction(1, n), "uniform risk")
        check(extract(raw, b, forms[:2], n, cap) is None, "false decoder hit")
        cover = extract(raw, b, forms, n, cap)
        check(cover is not None, "no cover found")
        x = decode(ins, cover, center_cap=1, limit=2, word_cap=2, max_small=0)
        check(x is not None and not any(violated(c, x) for c in ins.clauses), "bad assignment")
        results.append(dict(polarity=b, count=len(forms), cap=cap, error=str(err),
                            rows=sorted(cover), verified_message=x))
    same = syntax(n, [(0, 1)]*(k+2))
    check(same == (1, 1) and syntax(n, [(0, 1), (0, 0)]) is None, "normalization")
    check(extract(raw, 1, [(1 << n, 0)], n, n) is None, "invalid coordinate")
    no = small(False)
    sys_no = no.build(1)
    for rows in submasks((1 << no.rows)-1):
        chosen = frozenset(bits(rows))
        if not sys_no.missed(chosen):
            check(decode(no, chosen, center_cap=1, limit=2,
                         word_cap=2, max_small=0) is None, "false positive")
    return dict(dimension=n, raw=raw.dim, points=1 << d, width=raw.width,
                target_leaves=size(target), output=results)


def counterexamples():
    # With two unbiased but dependent bits and f(x)=x_0, the cube
    # x_1=1 has mass 1/2. Its only positive point has mass 1/100.
    w = (1, 49, 49, 1)
    check(sum(w[1::2]) == sum(w[2:]) == 50 > 2*w[3], "dependence")
    # An overlap claim for nonlinear graphs would also be false.
    # On h independent padding bits list one graph per padding word a.
    # It returns padding a over raw zeros, and padding 0 over raw ones.
    h, dim = 5, 4
    for f in [0xa553, 0xff00, 0xaaaa]:
        check(f.bit_count() == 1 << (dim-1), "control balance")
        cover = set()
        n_terms = 1 << h
        for a in range(n_terms):
            graph = {(x, 0 if f >> x & 1 else a) for x in range(1 << dim)}
            check(len(graph) == 1 << dim, "not a graph")
            cover.update(graph)
        wrong = sum(((x, a) in cover) == bool(f >> x & 1)
                    for x in range(1 << dim) for a in range(n_terms))
        check(wrong == 1 << (dim-1), "overlapping graph collapse")
    return dict(dependent_bits=[50, 2], graphs=1 << h, graph_error=str(Fraction(1, 2 << h)))


if __name__ == "__main__":
    answer = dict(impure=[cases(d) for d in range(4)], selector=polars(),
                  controls=counterexamples())
    out = Path(__file__).with_suffix(".json")
    report = json.dumps(answer, sort_keys=True, indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        out.write_text(report)
    check(out.read_text() == report, "stale overlap certificate")
    print(answer)
