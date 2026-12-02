"""Bounded exhaustive F5 prefix and primitive filter language check."""
import argparse
from collections import Counter, deque
from fractions import Fraction
from itertools import product, zip_longest
import json
from pathlib import Path
from filter_blocks import gcd as poly_gcd, correlation, golay, control_pairs, divide
import time

import low_degree as L
import p13_filters as finder
import prefix_filters as reference
from deflate import complementary, pair_from_quads, turyn, variants

P, ROOT = 5, 2


def verify(word, w, root=ROOT):
    d = len(w) - 1
    for j in range(len(word) + d):
        assert sum(w[d-k]*word[j-k][0] - root*w[k]*word[j-k][1]
                   for k in range(d+1) if 0 <= j-k < len(word)) % P == 0


def shortest_blocks(graph, length):
    initial, _, outgoing, incoming, final = graph
    # Keep only paths that can complete within the specified remaining length.
    viable = [set(final)]
    for _ in range(length):
        viable.append({old for new in viable[-1] for _, old in incoming.get(new, ())})
    layer = [(initial, ())]
    for i in range(length):
        layer = [(target, word+(letter,)) for state, word in layer
                 for letter, target in outgoing[state] if target in viable[length-i-1]]
        if len(layer) > 100_000:
            raise RuntimeError("shortest-block safety cap")
    return {word for _, word in layer}


def compare_block_language(graph, blocks):
    initial, states, outgoing, _, final = graph
    prefixes = {word[:j] for word in blocks for j in range(len(word))}
    edges = {state: dict(outgoing[state]) for state in states}
    start = (initial, ())
    queue = deque([start])
    previous = {start: None}
    while queue:
        state, prefix = key = queue.popleft()
        if (state in final) != (prefix == ()):
            good = state in final
            word = []
            while previous[key] is not None:
                key, letter = previous[key]
                word.append(letter)
            return tuple(reversed(word)), good, len(previous)
        for a in L.LETTERS:
            target = edges.get(state, {}).get(a)
            trial = None if prefix is None else prefix+(a,)
            branch = (
                () if trial in blocks else trial if trial in prefixes else None
            )
            other = target, branch
            if other not in previous:
                previous[other] = key, a
                queue.append(other)
    return None, None, len(previous)


def signs(word):
    return ["".join("+" if x == 1 else "-" for x in row) for row in zip(*word)]


def signed_masks(word):
    return tuple(sum((value == -1) << i for i, value in enumerate(row))
                 for row in zip(*word))


def known_small():
    known = {}
    specs = {
        "10-I": "P P -P Q Q*",
        "10-II": "P Q -Q* P* Q",
        "20-primitive": "P Q Q P -P P Q* -P* -P* P",
    }
    for name, spec in specs.items():
        length = int(name.split("-")[0])
        pairs = variants(pair_from_quads(spec.split()), length)
        known[name] = length, set(pairs)
    for name in ("10-I", "10-II"):
        ten = known[name][1]
        two = variants((0, 2), 2)
        twenty = set()
        for a, b in product(two, ten):
            for seed in (turyn(a, b, 2, 10), turyn(b, a, 10, 2)):
                twenty.update(variants(seed, 20))
        known[name+"-doubled"] = 20, twenty
    return known


def block_columns(blocks):
    if len(blocks) != 4:
        return None
    first = min(blocks)
    size = len(first)
    negative = tuple((-a, -b) for a, b in first)
    if negative not in blocks:
        return None
    second = min(blocks - {first, negative})
    u = tuple(tuple((x[row]+y[row])//2 for x, y in zip(first, second)) for row in range(2))
    v = tuple(tuple((x[row]-y[row])//2 for x, y in zip(first, second)) for row in range(2))
    if blocks != {tuple((e*u[0][j]+f*v[0][j], e*u[1][j]+f*v[1][j])
                         for j in range(size)) for e, f in product((-1, 1), repeat=2)}:
        return None
    return u, v


def gram_signature(columns, size):
    if columns is None:
        return None
    u, v = columns
    corr = correlation
    return [{k: value for k in range(1-size, size)
             if (value := sum(corr(a, b, k) for a, b in zip(left, right)))}
            for left, right in ((u, u), (v, v), (u, v))]


def array_complementary(arrays):
    k, m = len(arrays[0]), len(arrays[0][0])
    assert all(len(a) == k and all(len(row) == m for row in a) for a in arrays)
    assert all(abs(x) == 1 for a in arrays for row in a for x in row)
    for dr in range(1-k, k):
        for dj in range(1-m, m):
            value = sum(a[r][j] * a[r+dr][j+dj] for a in arrays
                        for r in range(max(0, -dr), min(k, k-dr))
                        for j in range(max(0, -dj), min(m, m-dj)))
            if value != (2*k*m if dr == dj == 0 else 0):
                return False
    return True


def divide_rational(a, b):
    rest = list(a)
    quotient = [0] * max(0, (len(a) - len(b) + 1))
    while len(rest) >= len(b):
        shift = len(rest) - len(b)
        scale = Fraction(rest[-1]) / b[-1]
        quotient[shift] = scale
        for j, c in enumerate(b):
            rest[shift+j] -= scale*c
        while rest and rest[-1] == 0:
            rest.pop()
    return tuple(quotient), tuple(rest)


def product_int(a, b):
    output = [0] * (len(a) + len(b) - 1)
    for j, x in enumerate(a):
        for k, y in enumerate(b):
            output[j+k] += x*y
    return tuple(output)


def quotient_int(a, b):
    result, remainder = divide_rational(a, b)
    assert not remainder and all(int(x) == x for x in result)
    return tuple(map(int, result))


def descend_array_pair(arrays):
    """Replay the rational gcd desubstitution proof for a 2 × m array pair."""
    (a, b), (c, d) = arrays
    left, right = a, c
    while right:
        left, right = right, divide_rational(left, right)[1]
    divisor = tuple(Fraction(x) / left[-1] for x in left)
    assert all(int(x) == x for x in divisor)
    divisor = tuple(map(int, divisor))
    u, v = quotient_int(a, divisor), quotient_int(c, divisor)
    partner = quotient_int(b[::-1], v)
    assert product_int(partner, u) == tuple(-j for j in d[::-1])
    assert len(divisor) == len(partner) and len(u) == len(v)
    assert all((x-y) % 2 == 0 for x, y in zip(divisor, partner))
    p = tuple((x+y)//2 for x, y in zip(divisor, partner))
    q = tuple((x-y)//2 for x, y in zip(divisor, partner))
    e = tuple(x+y for x, y in zip_longest(product_int(p, u), product_int(q, v), fillvalue=0))
    f = tuple(x-y for x, y in zip_longest(product_int(q, u[::-1]), product_int(p, v[::-1]), fillvalue=0))
    assert len(e) == len(f) == len(a)
    golay(e, f)
    return e, f


def dilated_controls(w, quartic_blocks):
    """Construct and decode exact k=2 controls, and measure the row gcds."""
    u, v = block_columns(quartic_blocks)
    size = len(u[0])
    decode = {tuple((e*u[0][j]+f*v[0][j], e*u[1][j]+f*v[1][j]) for j in range(size)): (e, f)
              for e, f in product((-1, 1), repeat=2)}
    assert set(decode) == quartic_blocks
    measurements = []
    for m, seed, x, y in control_pairs():
        if m not in (1, 2, 10):
            continue
        arrays = ((x, y), (x, tuple(-a for a in y)))
        assert array_complementary(arrays)
        e, f = arrays
        word = tuple(tuple(e[r][j]*u[row][t]+f[r][j]*v[row][t] for row in range(2))
                     for j in range(m) for t in range(size) for r in range(2))
        assert len(word) == 2*size*m
        seen = [[[], []], [[], []]]
        for j in range(m):
            for r in range(2):
                block = tuple(word[2*size*j+r:2*size*(j+1):2])
                alpha, beta = decode[block]
                seen[0][r].append(alpha)
                seen[1][r].append(beta)
        decoded = tuple(tuple(tuple(row) for row in a) for a in seen)
        assert decoded == arrays
        descend_array_pair(decoded)
        # Exercise the same factor descent on a second construction.
        alternate = ((x, y[::-1]), (y, tuple(-a for a in x[::-1])))
        assert array_complementary(alternate)
        descend_array_pair(alternate)
        assert complementary(*signed_masks(word), len(word))
        a, b = tuple(zip(*word))
        assert len(a)-len(poly_gcd(a, b)) == 8
        assert not divide(a, w)[1]
        assert not divide(b, w[::-1])[1]
        assert all(L.agreement(word[j]) == -L.agreement(word[-1-j])
                   for j in range(len(word)))
        for root in (2, 3):
            transformed = word if root == 2 else tuple((aa, -bb) for aa, bb in word)
            verify(transformed, w, root)
        measurements.append(dict(m=m, seed=seed, length=len(word), quotient_degree=8,
                                 common_gcd_degree=len(poly_gcd(b[::-1], a))-1))
    return measurements


def study(max_degree, cap):
    known = known_small()
    quartic_blocks = {}
    start = time.monotonic()
    for d in range(1, max_degree+1):
        prefixes, filters = Counter(), set()
        for seed in range(1 << (2*d-1)):
            if time.monotonic() - start > cap:
                raise RuntimeError("elapsed-time safety cap during prefix phase")
            sigma, a, b = finder.prefix(seed, d)
            space, nullity, _ = finder.solve_prefix(d, sigma, a, b, ROOT, P)
            if space is not None:
                if P**nullity > 100_000:
                    raise RuntimeError("prefix-space safety cap")
                filters.update(finder.enumerate_solutions(d, sigma, space, ROOT, P))
                prefixes[nullity] += 1
        if 2 <= d <= 4:
            expected = set().union(*(reference.field_solutions(r, P, ROOT)[0]
                                     for r in reference.cases(d)))
            assert filters == expected
        primitive = {w for w in filters if len(poly_gcd(w, w[::-1])) == 1}
        print(json.dumps(dict(type="prefix", degree=d, filters=len(filters),
                              primitive=len(primitive), nullities=prefixes)), flush=True)
        counts = Counter()
        shortest = Counter()
        mirrored = Counter()
        for w in sorted(primitive):
            if time.monotonic() - start > cap:
                raise RuntimeError("elapsed-time safety cap during DFA phase")
            graph = L.graph(w, P, ROOT)
            word = finder.shortest_word(graph)
            if word is None:
                continue
            size = len(word)
            verify(word, w)
            verify(tuple((a, -b) for a, b in word), w, 3)
            shortest[size] += 1
            blocks = shortest_blocks(graph, size)
            assert word in blocks
            diff, accepted, states = compare_block_language(graph, blocks)
            signature = gram_signature(block_columns(blocks), size)
            gram = signature == [{0: size}, {0: size}, {}]
            structure = None
            controls = None
            if d == 4:
                assert gram and diff is None
                quartic_blocks[w] = blocks
            if d == 6:
                assert signature == [{-10: -5, 0: 20, 10: -5}]*2 + [{}]
                assert diff is None
                structure = "nonconstant-norm-factor"
            if d == 8:
                assert not any(w[1::2]) and len(w[::2]) == 5
                quartic = quartic_blocks[w[::2]]
                reconstructed = {tuple(letter for ab in zip(even, odd) for letter in ab)
                                 for even, odd in product(quartic, repeat=2)}
                assert blocks == reconstructed and diff is None
                structure = "two-interleaved-quartic-streams"
                controls = dilated_controls(w, quartic)

            pair, _ = L.paired_bfs(graph, (d+2)//2)
            if pair is not None:
                L.verify_word(pair, w, P, ROOT)
                mirrored[len(pair)] += 1
            counts["admitted"] += 1
            counts["block_language"] += diff is None
            counts["four_gram_blocks"] += gram and diff is None
            classes = Counter()
            for block in blocks:
                ab = signed_masks(block)
                if complementary(*ab, size):
                    candidates = [label for label, (n, pairs) in known.items()
                                  if n == size and ab in pairs]
                    classes["/".join(candidates) or "unclassified_golay"] += 1
                else:
                    classes["not_golay"] += 1
            if diff is not None and accepted:
                verify(diff, w)
            print(json.dumps(dict(
                type="admitted", degree=d, w=w, minimum=size, shortest_blocks=len(blocks),
                graph_states=len(graph[1]), comparison_states=states,
                gram=gram, gram_signature=signature, structure=structure, controls=controls,
                block_language=diff is None, classes=classes,
                mirror_minimum=len(pair) if pair else None,
                difference=signs(diff) if diff else None, difference_is_accepted=accepted,
                shortest_example=signs(word),
            )), flush=True)
        print(json.dumps(dict(type="complete", degree=d, counts=counts,
                              shortest_lengths=shortest, mirrored_lengths=mirrored,
                              elapsed=time.monotonic()-start)), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-degree", type=int, choices=range(1, 9), default=8)
    parser.add_argument("--seconds-cap", type=float, default=180)
    args = parser.parse_args()
    study(args.max_degree, args.seconds_cap)
