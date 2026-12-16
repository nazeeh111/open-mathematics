"""Regenerate small finite certificates and compare them to the saved transcript.

Run with --emit to print a fresh JSON document. All integers here count
points or leaves, not empirical frequency estimates.
"""

import json
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path

from reduction import (Branch, CSP, Edge, RowCode, Target, evaluate, extract,
                       leaves, make_cover, row_code, walk)


def require(condition, msg):
    if not condition:
        raise AssertionError(msg)


def contact():
    """Test lower bound without invoking the constructed oracle.

    Enumerate all three-bit targets. Compute their true zero certificate
    widths, then the entire size/error frontier via a subcube recursion.
    """
    count, tested = 0, 0
    for truth in range(1 << 8):
        if truth.bit_count() > 4:
            continue
        pos = [truth >> i & 1 for i in range(8)]

        @lru_cache(None)
        def solve(points, size):
            ones = sum(pos[x] for x in points)
            best = min(ones, len(points)-ones)
            for i in range(3):
                left = tuple(x for x in points if not x >> i & 1)
                right = tuple(x for x in points if x >> i & 1)
                if left and right:
                    for k in range(1, size):
                        best = min(best, solve(left, k) + solve(right, size-k))
            return best

        support = [x for x in range(8) if pos[x]]
        zwidth = min(mask.bit_count() for mask in range(8)
                     if len({x & mask for x in support}) < 1 << mask.bit_count())
        if zwidth <= 1:
            continue
        count += 1
        # For this tiny test use the exact excluded depths and all budgets.
        for d in range(zwidth):
            for size in range(1, 9):
                err = solve(tuple(range(8)), size)
                require((8-len(support)) * (1 << d) <=
                        8*size + err*8*(1 << d), "charge inequality")
                tested += 1
    return {"targets": count, "frontier_checks": tested}


def all_faces(n, d):
    for width in range(d+1):
        for coords in combinations(range(n), width):
            mask = sum(1 << i for i in coords)
            for y in product((0, 1), repeat=width):
                yield mask, sum(b << i for b, i in zip(y, coords))


def sparse_color():
    records = []
    for b in (1, 2):
        c = row_code(b)
        total = c.check()
        records.append({"b": b, "words": len(c.table),
                        "reserved": comb(8*b, b)*(4**b), "checks": total,
                        "representatives": list(c.canonical)})
    return records


def truth_and_decode():
    """Fully materialize an ordinary tree, add a balancing bit, and recheck."""
    c = RowCode(2, 1, 2, (0, 1, 1, 0), (0, 1))
    target = Target(3, ((0, 1), (0, 2), (1, 2)), c, 1, 2, 1)
    t = target.compile_cover((0, 1))
    cert = extract(target, t, target.n)
    require(cert is not None, "missing zero certificate")
    mask, values = cert

    def opposite(tree):
        if isinstance(tree, int):
            return 1-tree
        return Branch(tree.bit, opposite(tree.zero), opposite(tree.one))

    balanced = Branch(target.n, t, opposite(t))
    table = [target(x) for x in range(1 << target.n)]
    require(all(not y for x, y in enumerate(table) if x & mask == values),
            "nonzero extension of extracted certificate")
    all_bits = (1 << target.n)-1
    labels = [table[x & all_bits] ^ ((x >> target.n) & 1)
              for x in range(1 << (target.n+2))]
    require(sum(labels)*2 == len(labels), "balance")
    require(all(evaluate(balanced, x) == label for x, label in enumerate(labels)),
            "balancing or dummy restriction")
    return {"raw_bits": target.n, "raw_ones": sum(table), "unfolded_leaves": leaves(t),
            "reachable_leaves": sum(1 for _ in walk(t, target.n)),
            "certificate": list(cert), "balanced_with_dummy_points": len(labels),
            "balanced_ones": sum(labels), "balanced_errors": 0}


def completion():
    """Direct witness for a finite NO gadget with no zero certificate of width 2.

    Six disjoint pairs of rows, three comparison clusters, and two
    private bits per term. A strength-two code is parity on three bits.
    """
    code = RowCode(3, 2, 2, tuple(i.bit_count() % 2 for i in range(8)), (0, 1))
    code.check()
    o = Target(12, tuple((2*i, 2*i+1) for i in range(6)), code, 2, 2, 2)
    checked = 0
    for mask, values in all_faces(o.n, 2):
        cert = o.force_one(mask, values)
        require(cert is not None, "uncovered face")
        j, extra, val = cert
        require(mask & extra == 0 and extra.bit_count() <= o.W, "pin budget")
        # Decode the term directly from public bit positions.
        forced = mask | extra
        assignment = values | val
        rows = (assignment >> (6*j)) & 63
        require((forced >> (6*j)) & 63 == 63, "missing row pins")
        require((rows & 7).bit_count() % 2 == 0 and (rows >> 3).bit_count() % 2 == 0,
                "parity requirements")
        require((assignment >> (36+2*j)) & 3 == 3, "guards")
        require(forced & (1 << (48+j//2)), "free comparison")
        require((assignment >> (48+j//2)) & 1 == j % 2, "lost comparison")
        checked += 1
    return {"bits": o.n, "width": o.W, "depth": 2, "faces": checked}


def rectangle_end_to_end(use_lists=False):
    """Single equality edge. Check the CSP-to-tree interface by symbolic leaves."""
    instance = CSP(2, 2, (Edge(0, 1, 9),))
    g = make_cover(instance, 1 if use_lists else 2)
    witness = g.witness((1, 1))
    # The last bit is xored into every preceding bit, so any
    # one pin leaves every color possible.
    colors = 4 if use_lists else 16
    code = RowCode(colors.bit_length(), 1, colors,
                   tuple((x % colors) ^ (colors-1 if x >= colors else 0)
                         for x in range(2*colors)), tuple(range(colors)))
    code.check()
    if use_lists:
        o = Target(len(g.rows), g.incidence, code, 1, 16, 1, list_limit=2)
    else:
        o = Target(len(g.rows), g.incidence, code, 1, len(g.names), 1)
    tree = o.compile_cover(witness)
    total, paths = 0, 0
    for p, v, y in walk(tree, o.n):
        total += 1 << (o.n-p.bit_count())
        paths += 1
        if y == 0:
            require(o.zero_certificate(p, v), "zero path")
        else:
            require(any((t.support & ~p == 0 and o.success(j, v))
                        for j, t in enumerate(o.terms)), "one path")
    require(total == 1 << o.n, "incomplete path partition")
    return {"vertices": instance.n, "rows": o.nrows, "terms": len(g.names),
            "bits": o.n, "witness_rows": list(witness), "reachable_paths": paths,
            "unfolded_leaves": leaves(tree), "points_partitioned": str(total)}


def elimination():
    """Every comparison order for four slots, one possibly shared term."""
    pairs = tuple(combinations(range(4), 2))
    total = feasible = overlap = 0
    for wins in range(64):
        for term in range(1, 16):
            for active in range(1, 16):
                total += 1
                if not (active & term):
                    continue
                def winner(a, b):
                    return b if wins >> pairs.index((a, b)) & 1 else a
                if any((term >> a ^ term >> b) & 1 and not (term >> winner(a, b) & 1)
                       for a, b in pairs):
                    continue
                feasible += 1
                overlap += (active & term).bit_count() >= 2

                def visit(u):
                    require(u & term, "elimination lost a shared term")
                    for a, b in pairs:
                        if u >> a & 1 and u >> b & 1:
                            visit(u ^ (1 << (a+b-winner(a, b))))
                visit(active)
    return {"triples": total, "feasible_covered": feasible, "overlap": overlap}


def list_tree():
    """Decode overlapping lists from the public specification on all inputs."""
    c = RowCode(2, 1, 2, (0, 1, 1, 0), (0, 1))
    o = Target(2, ((0, 1), (0,), (1,)), c, 1, 4, 1, list_limit=2)
    expected = ((0, 1), (), (0, 2), ())
    require(o.lists == expected and o.n == 13, "slot indexing")
    tree = o.compile_cover((0, 1))
    # Rows at [0,2) and [2,4), then three private bits, then the six
    # lexicographic pairs. Event 0 has no requirement on pair (0,2).
    counts = [0, 0, 0]
    shared = set()
    positive = 0
    for x in range(1 << 13):
        a, b = x & 3, x >> 2 & 3
        u, v = a in (0, 3), b in (0, 3)
        rows = (u and v and (a == 0 or b == 0), u, v)
        success = [ok and bool(x >> (4+j) & 1) for j, ok in enumerate(rows)]
        for i, (left, right) in enumerate(combinations(range(4), 2)):
            win, lose = (right, left) if x >> (7+i) & 1 else (left, right)
            for j in expected[lose]:
                if j not in expected[win]:
                    success[j] = False
        for j, y in enumerate(success):
            require(o.success(j, x) == y, "overlap rule disagrees")
            counts[j] += y
        if success[0]:
            shared.add(x >> 8 & 1)
        positive += any(success)
        require(o(x) == evaluate(tree, x) == int(any(success)), "overlapping-list tree")
    require(shared == {0, 1}, "a shared comparison was improperly constrained")
    return {"bits": o.n, "points": 1 << o.n, "positive": positive,
            "per_event_ones": counts, "both_shared_winners": True,
            "unfolded_leaves": leaves(tree), "width": o.W}


def list_pins():
    """Two pins, including every pair of auxiliary pins in a list gadget."""
    c = RowCode(2, 1, 2, (0, 1, 1, 0), (0, 1))
    o = Target(6, tuple((i,) for i in range(6) for _ in range(2)),
               c, 1, 3, 1, list_limit=2)
    max_load = max(sum(bool(t.fixed >> bit & 1) for t in o.terms)
                   for bit in range(12, o.n))
    require(max_load == 4, "the two-list incidence cap should be tight")
    checked = 0
    for mask, values in all_faces(o.n, 2):
        ext = o.force_one(mask, values)
        require(ext is not None, "no forced event")
        j, extra, val = ext
        require(not mask & extra and extra.bit_count() <= o.W, "pin budget")
        require(o.terms[j].support & ~(mask | extra) == 0 and o.success(j, val | values),
                "witness is not a forcing assignment")
        checked += 1
    return {"bits": o.n, "width": o.W, "depth": 2, "faces": checked,
            "max_auxiliary_load": max_load}


def greedy_bounds():
    """Exact arithmetic only. Probability estimates are proved in the paper."""
    resample = Fraction(sum(x != y for x, y in product((-1, 1), repeat=2)), 4)
    require(2*resample == 1 and resample < 2*Fraction(3, 8), "influence normalization")
    h, w, m, j = 1 << 18, 21, 23, 24
    u, p = Fraction(1, 8*h), Fraction(1, 1 << m)
    eps = p/4096
    top = 2*p*u
    D = m+12*h*w+h
    require(1-(1-u)**4 >= 3*u > 2*u, "influence")
    require(2*(1-p)+25*h*p <= 3 and D <= 254*h, "comparator")
    require(1/eps == 1 << 35 and 9/eps < 1 << 39, "logarithm")
    require(top < 2*eps/(3*j) and top < p*h/(6*j*3*254*h), "score comparisons")
    cap = 4 * 3 * 254*h * 39
    # The smaller tolerance is still in Phase 1 just after the guards.
    require(eps*D < p*h/16 < p*h/6, "high-cost threshold")
    rho = 1-(1-u)**4
    a = 1-u
    require(4*u < Fraction(1, 4) and 4*u*a**3 < rho, "quarter rule at guards and gates")
    require(1+a+a**2/2+a**3/6+a**4/24 > Fraction(8, 3), "fallback Taylor bound")
    require(4*2*u*Fraction(3, 8) <= rho, "quarter rule at fallback")
    require(rho/4 >= Fraction(3, 32*h), "cost per unread bit")
    require(3*(1+cap//4) < h*h, "crossing entropy comparison")
    # At the exact second tolerance C_*/D_*, bound it from above without
    # forming the exponentially large denominator of C_*.
    require(p*(Fraction(h, 2)+12*h*w*u)/(12*h*w) < p/32, "second tolerance")
    require(5+2*3*254*h < h*h-1, "late-phase comparison")
    require(cap < h*h-1, "leaf comparison")
    n, eta = m+h*h+12*h*w, p/(1 << 44)
    require((1 << 36) < n < (1 << 37) and 100/p < n, "sampled cell depth")
    require(2*n+1 <= 1 << 39, "sampled cell count")
    require(Fraction(3, 4)/Fraction(9, 8) > Fraction(1, 2)/Fraction(7, 8),
            "conditional score comparison")
    # The geometric sum prefactor divided by (nj)^5 decreases with j.
    require(4*n*(1+384*100*n/(u*p)) <= n**5, "all score prefixes")
    exponent = u*p/(38400*eta)
    require(exponent > 200 and 2*100 < n**117, "simultaneous concentration")
    require(p/50+4*eta < p/8, "remaining conditional mass")
    sampler_cap = 4 * 3 * 254*h * 72
    require(18/eta < 1 << 72 and sampler_cap < h*h-2 < n, "sampled split bound")
    return {"h": h, "guard_bits": m, "inverse_error": int(1/eps),
            "score_over_guard_mass": str(top/p),
            "lemma_4_4_lower_over_guard_mass": str(2*eps/(3*j*p)),
            "lemma_4_5_lower_over_guard_mass": str(Fraction(1, 6*j*3*254)),
            "log2_one_plus_phase1_cap_upper": 1+cap//4,
            "tripled_crossing_entropy_strict_lower": h*h,
            "log2_one_plus_phase2_cap_upper": 5+2*3*254*h,
            "log2_relaxed_cap_upper": cap, "log2_leaf_count_strict_lower": h*h-1,
            "sampled_dimension": n, "sampled_inverse_error": int(1/eta),
            "sampled_concentration_exponent": str(exponent),
            "log2_sampled_split_cap_upper": sampler_cap}


def affine_isolation():
    """A direct replacement would switch on two events, cancelling parity."""
    from affine import affine_code, echelon, guard_bits, isolate, protected, recover, solve
    from spectrum import indicators

    o = Target(0, ((), (), ()), affine_code(1), 0, 1, 28)
    equations = [((1 << j) | (1 << (28+j)), 0) for j in range(28)]
    initial = echelon(o.n, equations)
    naive = solve(initial, guard_bits(o, 1))
    require(indicators(o, naive) == 3, "guard collision was not exercised")
    refined, marked = protected(o, equations, 0)
    cert = isolate(o, refined, marked, 0)
    require(cert is not None and recover(o, refined, cert) == 0, "failed inverse")
    require(indicators(o, cert.image) == 1 << cert.active, "not isolated")
    require(all((cert.image & m).bit_count() % 2 == rhs for m, rhs in equations),
            "the image escaped the affine cell")
    return {"raw_bits": o.n, "rank": len(initial), "protected": list(marked),
            "refined_rank": len(refined), "naive_success_mask": indicators(o, naive),
            "isolated_event": cert.active, "image": cert.image, "original": 0}


def explicit_inputs():
    """Check the descriptions without using a witness in their construction."""
    from formulas import binary_polynomial, polynomial_value
    from spectrum import (compile_buckets, indicators, kushilevitz, real_polynomial,
                          walsh)

    o = Target(2, ((0,),)*3 + ((1,),)*3, RowCode(1, 0, 2, (0, 1), (0, 1)),
               0, 2, 1, list_limit=2, bucket_size=2, bucket_group=2)
    poly = binary_polynomial(o)
    real = real_polynomial(o)
    spectrum = walsh(real)
    raw = [indicators(o, x) for x in range(1 << o.n)]
    truth = [kushilevitz(v) ^ z for z in (0, 1) for v in raw]
    require(2*sum(truth) == len(truth), "balance")
    for x in range(len(truth)):
        signs = raw[x & ((1 << o.n)-1)]
        require(polynomial_value(poly, x) == ((signs.bit_count() % 2) ^ (x >> o.n)),
                "binary polynomial")
        require(sum(c for m, c in real.items() if m & x == m) == truth[x], "real polynomial")
    # Invert the supplied spectrum, scaling out the exact common denominator.
    vector = [0]*len(truth)
    for m, c in spectrum.items():
        scaled = c*len(truth)
        require(scaled.denominator == 1, "non-dyadic Walsh coefficient")
        vector[m] = int(scaled)
    for bit in range(o.n+1):
        shift = 1 << bit
        for i in range(len(truth)):
            if not i & shift:
                a, b = vector[i], vector[i | shift]
                vector[i], vector[i | shift] = a+b, a-b
    require(vector == [len(truth)*v for v in truth], "inverse Walsh transform")
    counts = []
    sizes = []
    for gate in (lambda m: int(bool(m)), lambda m: m.bit_count() % 2, kushilevitz):
        tree = compile_buckets(o, (0, 1), gate)
        require(all(evaluate(tree, x) == gate(m) for x, m in enumerate(raw)),
                "two-stage comparison")
        counts.append(sum(map(gate, raw)))
        sizes.append(leaves(tree))
    return {"raw_bits": o.n, "balanced_points": len(truth),
            "raw_positives_or_parity_kushilevitz": counts, "unfolded_leaves": sizes,
            "coefficients_binary_real_walsh": [len(t) for t in (poly, real, spectrum)],
            "degrees_binary_real_walsh": [max(m.bit_count() for m in t)
                                          for t in (poly, real, spectrum)]}


def address():
    """Use one original variable, a replacement and three ordinary selectors."""
    from address_frontier import Embedded

    e = Embedded(1, 4)
    tree = e.exact(Branch(0, 1, 0))
    require(leaves(tree) <= e.n, "address budget")
    table = [e.query(lambda u: 1-u, x) for x in range(1 << e.n)]
    require(all(evaluate(tree, x) == v for x, v in enumerate(table)), "address evaluation")
    require(sum(table)*2 == len(table), "address balance")
    relevant = [j for j in range(e.n) if any(
        v != table[x ^ (1 << j)] for x, v in enumerate(table))]
    require(len(relevant) >= e.n-2*e.d, "too few relevant coordinates")
    require(e.restrict(tree, 0) == Branch(0, 1, 0), "address recovery")
    return {"bits": e.n, "positives": sum(table), "points": len(table),
            "leaves": leaves(tree), "relevant": relevant}


def replay():
    return {"contact": contact(), "tables": sparse_color(),
            "affine": affine_isolation(), "descriptions": explicit_inputs(),
            "address": address(),
            "yes": truth_and_decode(), "no": completion(),
            "csp_pipeline": rectangle_end_to_end(), "greedy": greedy_bounds(),
            "elimination": elimination(), "list_tree": list_tree(), "list_pins": list_pins(),
            "list_csp_pipeline": rectangle_end_to_end(use_lists=True)}


if __name__ == "__main__":
    actual = replay()
    if sys.argv[1:] == ["--emit"]:
        print(json.dumps(actual, indent=2, sort_keys=True))
    else:
        require(actual == json.loads(Path(__file__).with_name("certificates.json").read_text()),
                "certificate transcript changed")
        print("Verified every entry in certificates.json")
