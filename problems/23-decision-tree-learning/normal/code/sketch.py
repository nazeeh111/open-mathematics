"""Parity blocks, erasure repair, tensor membership and joint witnesses.

The examples are exact finite checks. Tiny dimensions and list caps are
chosen to exercise the decisions in the proof, not to instantiate its
asymptotic failure exponents. Python 3.10+, standard library only.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "direct" / "code"))
from erasure import Field, Grid, combine, evaluate, grid_index, inner, parity, spanning_subset


def check(condition, why):
    if not condition:
        raise ArithmeticError(why)


def positions(x):
    while x:
        v = x & -x
        yield v.bit_length()-1
        x ^= v


def basis(rows):
    """Indices of a maximal independent subfamily of the given rows."""
    seen = {}
    keep = []
    for i, v in enumerate(rows):
        while v:
            p = v.bit_length()-1
            if p not in seen:
                seen[p] = v
                keep.append(i)
                break
            v ^= seen[p]
    return tuple(keep)


def span(gens):
    out = {0}
    for x in gens:
        if x not in out:
            out.update([x ^ y for y in out])
    return frozenset(out)


def subspaces(d):
    spaces = {frozenset([0])}
    for x in range(1, 1 << d):
        spaces |= {span((*v, x)) for v in spaces if x not in v}
    return sorted(spaces, key=lambda s: (len(s), sorted(s)))


def dim(space):
    d = len(space).bit_length()-1
    check(len(space) == 1 << d and 0 in space, "not a binary space")
    return d


def checks_for_tensor():
    # Four by four over GF(4). The data square is two by two. Of its
    # eight bits, seven carry the message and one must vanish.
    E = Grid(2, 2, 2, 7)
    F, enc = Field(E.bits), inner(E.bits)
    g = E.generator()
    w = len(enc)
    dec = tuple(spanning_subset(enc, tuple(range(w)), 1 << b) for b in range(E.bits))
    check(all(p is not None for p in dec), "inner left inverse")
    points = list(product(range(F.size), repeat=2))

    def coord(t, i):
        return w*grid_index(t, F.size)+i

    def decoded(t, j):
        return sum(1 << coord(t, k) for k in dec[j])

    local = []
    for t in points:
        for i, r in enumerate(enc):
            value = 1 << coord(t, i)
            for b in positions(r):
                value ^= decoded(t, b)
            local.append(value)
    before = len(basis(local))
    axis = []
    for j in range(2):
        for t in points:
            if t[j] < 2:
                continue
            for bit in range(2):
                eq = decoded(t, bit)
                for i in range(2):
                    z = list(t)
                    z[j] = i
                    factor = F.lagrange(2, i, t[j])
                    for b in range(2):
                        if F.mul(factor, 1 << b) >> bit & 1:
                            eq ^= decoded(z, b)
                axis.append(eq)
    checks = local + axis
    no_padding = len(basis(checks))
    checks.append(decoded((1, 1), 1))
    complete = len(basis(checks))
    check(before == E.length-32 and no_padding == E.length-8
          and complete == E.length-7, "incorrect tensor dimensions")
    check(len(basis(g)) == 7, "generator loss")
    for row in checks:
        check(combine(g, positions(row)) == 0, "a check rejects a codeword")
    words = [evaluate(g, x) for x in range(1 << E.message_bits)]
    check(len(set(words)) == len(words), "code collision")
    missing_pad = evaluate(Grid(2, 2, 2, 8).generator(), 1 << 7)
    check(all(not parity(missing_pad & row) for row in checks[:-1])
          and parity(missing_pad & checks[-1]), "omitting the padding check")
    distances = [x.bit_count() for x in words[1:]]
    check(128*min(distances) > E.length, "code distance")
    # For each target symbol erase four bits of that symbol. Recover
    # every bit at the point along a punctured line without using it.
    repairs = 0
    largest = 0
    for t in points:
        for j in range(2):
            live = [coord(z, i) for z in points if z[j] != t[j]
                    and z[1-j] == t[1-j] for i in range(w)]
            for i in range(w):
                rec = spanning_subset(g, live, g[coord(t, i)])
                check(rec is not None and combine(g, rec) == g[coord(t, i)],
                      "lost symbol not locally repaired")
                repairs += 1
                largest = max(largest, len(rec))
        gone = {coord(t, i) for i in range(4)}
        for bit in range(7):
            rec = E.repair(g, gone, bit)
            check(not gone.intersection(rec) and combine(g, rec) == 1 << bit,
                  "incorrect message bit")
            repairs += 1
    return dict(length=E.length, words=len(words), distance=min(distances),
                ranks=[before, no_padding, complete], checks=len(checks),
                repairs=repairs, largest_symbol_repair=largest)


def gates(rng, n, h, draws):
    """Each gate is independent. Positions are sampled with replacement."""
    rows = []
    for _ in range(h):
        word = 0
        for _ in range(draws):
            i = rng.randrange(n)
            if rng.getrandbits(1):
                word ^= 1 << i
        rows.append(word)
    return tuple(rows)


def compression(block, g):
    return tuple(combine(g, positions(b)) for b in block)

G = (1, 2, 4, 8, 3, 6, 12, 15)


def characters():
    d = 4
    spaces = subspaces(d)
    check(len(spaces) == 67, "all subspaces")
    # Regenerate the gated sampling distribution, without floating point.
    histogram = Counter()
    choices = [(i, bit) for i in range(len(G)) for bit in (0, 1)]
    for sample in product(choices, repeat=3):
        form = 0
        for i, bit in sample:
            if bit:
                form ^= G[i]
        histogram[form] += 1
    total = sum(histogram.values())
    check(total == 4096 and len(histogram) == 16, "gated sample space")
    count = 0
    for space in spaces:
        left = sum(n for m, n in histogram.items() if all(not parity(m & y) for y in space))
        right = sum((2*(len(G)-evaluate(G, y).bit_count()))**3 for y in space)
        check(left*len(space) == right, "character projection")
        count += 1
    rng = Random(23866)
    family = [compression(gates(rng, len(G), 6, 7), G) for _ in range(64)]
    good = []
    for space in spaces[1:]:
        good.append(sum(2*dim({evaluate(b, x) for x in space}) >= dim(space) for b in family))
    check(min(good) >= len(family)//2, "universal rank condition")
    # Without the independent gate, for the all-ones message of the
    # identity code an even number of samples always vanishes.
    ungated = [G[i] ^ G[j] for i, j in product(range(d), repeat=2)]
    check(all(not parity(row & 15) for row in ungated), "ungated control")
    return dict(samples=total, projections=count, blocks=len(family),
                least_good=min(good), ungated_failures=len(ungated))


def partitions(xs):
    if not xs:
        yield ()
        return
    i = xs[0]
    for tail in partitions(xs[1:]):
        yield ((i,),)+tail
        for j, old in enumerate(tail):
            yield tail[:j]+((i,)+old,)+tail[j+1:]


def center_tests():
    """All partitions of the first seven positions, with position 7 erased.

    A path to its center is one edge for each non-center in a part.
    Linear membership tests retain only paths used by a basis. Other
    predicted coordinates must be checked using their own paths.
    """
    checks = [(1 << i) ^ G[i] for i in range(4, len(G))]
    count = gate_pass = differs = unsafe = path_ok = wrong_parity = 0
    g = G
    live = range(7)
    repairs = [(i,) for i in live]+[(4, 6)]
    check(combine(g, repairs[-1]) == g[-1], "erased symbol")
    stored = []
    for parts in partitions(tuple(live)):
        count += 1
        centers = tuple(p[0] for p in parts)
        pi = {t: j for j, p in enumerate(parts) for t in p}
        copy = [1 << pi[i] for i in live]
        z = tuple(combine(copy, r) for r in repairs)
        # The message is systematic in positions 0, 1, 2, 3.
        L = z[:4]
        rows = tuple(combine(z, positions(c)) for c in checks)
        selected = basis(rows)
        need = {idx for i in selected for t in positions(checks[i]) for idx in repairs[t]}
        valid = [y for y in range(1 << len(parts))
                 if not any(parity(rows[i] & y) for i in selected)]
        images = [evaluate(L, y) for y in valid]
        check(len(set(images)) == len(valid), "L is not injective")
        for y, x in zip(valid, images):
            check(evaluate(z, y) == evaluate(g, x), "local basis does not suffice")
        for x in range(16):
            actual = evaluate(g, x)
            y = sum(((actual >> p & 1) << j) for j, p in enumerate(centers))
            predicted = evaluate(z, y)
            matched = {i for i in live if not (actual ^ predicted) >> i & 1}
            if not need <= matched:
                continue
            gate_pass += 1
            check(y in valid, "basis paths failed")
            differs += int(x != evaluate(L, y))
            if actual != predicted:
                unsafe += 1
                if not stored:
                    stored = [parts, sorted(need), x, evaluate(L, y)]
            for mask in range(1 << len(g)):
                wrong_parity += parity(mask & (actual ^ predicted))
                needed = {i for j in positions(mask) for i in repairs[j]}
                if needed <= matched:
                    check(parity(mask & actual) == parity(mask & predicted), "missing path")
                    path_ok += 1
    check(count == 877 and unsafe == differs > 0, "no negative path witness")
    check(wrong_parity == differs*(1 << (len(g)-1)), "negative control count")
    return dict(partitions=count, pass_basis=gate_pass, original_can_differ=differs,
                parity_masks=1 << len(g), wrong_without_paths=wrong_parity,
                agreeing_parities=path_ok, example=stored)

def grid_witness():
    """Four rows of four choices with redundant four-bit range encodings.

    The synthetic primary masks copy each bit from a dedicated center.
    We test several rounds of rank compression, a final list, one
    impossible joint test and one satisfiable grid. This test does not
    search for the large random position table of the asymptotic proof.
    """
    d, T, H = 16, 2, 8
    code = tuple(1 << i for i in range(d))+(0x5555, 0xAAAA)
    rng = Random(777142)
    blocks = [compression(gates(rng, len(code), H, 9), code) for _ in range(40)]
    target = 0x3210
    space = frozenset(range(1 << d))
    eligible = list(enumerate(blocks))
    selected = []
    sizes = [dim(space)]
    while dim(space) > 4*T:
        prev = dim(space)
        for i, block in eligible:
            image = {evaluate(block, x) for x in space}
            if 2*dim(image) >= prev and evaluate(block, target):
                break
        else:
            raise ArithmeticError("rank draw failed")
        admitted = {evaluate(block, target)}
        contain = span(admitted)
        check(len(admitted) < T and 0 in contain - admitted, "need a true span")
        selected.append((i, admitted))
        space = frozenset(x for x in space if evaluate(block, x) in contain)
        check(target in space and 2*dim(space) <= prev + 2*T, "rank loss")
        sizes.append(dim(space))
        eligible = [(j, b) for j, b in eligible if i != j]
    check(len(sizes) >= 3 and len(space) <= 1 << (4*T), "no repeated contraction")

    def bad(x, delete):
        vals = [(x >> (4*i)) & 15 for i in range(4)]
        for j, v in enumerate(vals):
            if v >= 4:
                yield (j,)
        for i, j in combinations(range(4), 2):
            # Require increasing columns and optionally remove the edge
            # between the chosen vertices of rows zero and one.
            if vals[i] >= vals[j] or (delete and (i, j, vals[i], vals[j]) == (0, 1, 0, 1)):
                yield (i, j)

    check([x for x in space if not list(bad(x, False))] == [target], "verified recovery")
    failed = {next(bad(x, True)) for x in space}
    check(failed, "missing rejecting predicate")
    # Check every message with the original admitted words, not only
    # center values remaining after the successive span restrictions.
    passing = 0
    for x in range(1 << d):
        if all(evaluate(blocks[i], x) in words for i, words in selected):
            passing += 1
            check(x in space and failed.intersection(bad(x, True)),
                  "possible joint test")
    check(passing and not list(bad(target, False)), "positive instance")
    return dict(before_after=sizes, selected=[i for i, _ in selected],
                final_candidates=len(space), passing_masks=passing,
                predicate_witnesses=sorted(failed), recovered=hex(target))


if __name__ == "__main__":
    result = dict(tensor=checks_for_tensor(), character=characters(),
                  centers=center_tests(), grid=grid_witness())
    data = json.dumps(result, sort_keys=True, indent=2)+"\n"
    out = Path(__file__).with_suffix(".json")
    if sys.argv[1:] == ["--write"]:
        out.write_text(data)
    check(out.read_text() == data, "stale rank certificate")
    print(result)
