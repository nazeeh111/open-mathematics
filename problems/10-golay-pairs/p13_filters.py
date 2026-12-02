"""Fixed-F13 prefix and finite-language audit, with explicit resource caps.

No Gaussian lifting, prime enumeration or raw Golay-length search is used.
Root 8 is equivalent to root 5 by B -> -B (same W, same language length).
"""
from collections import Counter, deque
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import time
import low_degree as L

P = 13
ROOT = 5


def prefix(seed, degree):
    sigma = -1 if seed & 1 else 1
    a = (1,) + tuple(-1 if seed >> j & 1 else 1 for j in range(1, degree))
    b = (sigma,) + tuple(-1 if seed >> (degree-1+j) & 1 else 1 for j in range(1, degree))
    return sigma, a, b


def solve_prefix(degree, sigma, a, b, root=ROOT, prime=P):
    size = degree-1
    def at(poly, j):
        return poly[j] if 0 <= j < len(poly) else 0
    rows = [[(at(a, j-degree+t) - root*at(b, j-t)) % prime
             for t in range(1, degree)] + [root*(b[j]-sigma*a[j]) % prime]
            for j in range(1, degree)]
    original = [row[:] for row in rows]
    pivots = []
    for col in range(size):
        pivot = next((j for j in range(len(pivots), size) if rows[j][col]), None)
        if pivot is None:
            continue
        target = len(pivots)
        rows[target], rows[pivot] = rows[pivot], rows[target]
        inv = pow(rows[target][col], -1, prime)
        rows[target] = [x*inv % prime for x in rows[target]]
        for j in range(size):
            if j != target and rows[j][col]:
                value = rows[j][col]
                rows[j] = [(x-value*y) % prime for x, y in zip(rows[j], rows[target])]
        pivots.append(col)
    nullity = size-len(pivots)
    if any(not any(row[:size]) and row[-1] for row in rows):
        return None, nullity, original
    free = [j for j in range(size) if j not in pivots]
    base = [0]*size
    for row, col in zip(rows, pivots):
        base[col] = row[-1]
    generators = []
    for j in free:
        vector = [0]*size
        vector[j] = 1
        for row, col in zip(rows, pivots):
            vector[col] = -row[j] % prime
        generators.append(tuple(vector))
    return (tuple(base), tuple(generators)), nullity, original


def enumerate_solutions(degree, sigma, space, root=ROOT, prime=P):
    base, generators = space
    for values in product(range(prime), repeat=len(generators)):
        middle = tuple((x + sum(c*g[j] for c, g in zip(values, generators))) % prime
                       for j, x in enumerate(base))
        yield (1,) + middle + (sigma*root % prime,)


def shortest_word(automaton):
    initial, _, outgoing, _, final = automaton
    todo = deque([initial])
    previous = {initial: None}
    while todo:
        state = todo.popleft()
        if state in final and state != initial:
            word = []
            while previous[state] is not None:
                state, letter = previous[state]
                word.append(letter)
            return tuple(reversed(word))
        for letter, target in outgoing[state]:
            if target not in previous:
                previous[target] = state, letter
                todo.append(target)
    return None


def verify_word(word, w, root=ROOT):
    degree = len(w)-1
    assert word and len(word) % P == 0
    for j in range(len(word)+degree):
        assert sum(w[degree-k]*word[j-k][0] - root*w[k]*word[j-k][1]
                   for k in range(degree+1) if 0 <= j-k < len(word)) % P == 0


def self_test():
    # Independent brute force for the small singular/non-singular prefix systems.
    for degree in (2, 3):
        for seed in range(1 << (2*degree-1)):
            sigma, a, b = prefix(seed, degree)
            space, _, matrix = solve_prefix(degree, sigma, a, b)
            got = set(enumerate_solutions(degree, sigma, space)) if space is not None else set()
            expected = {(1,) + middle + (sigma*ROOT % P,)
                        for middle in product(range(P), repeat=degree-1)
                        if all(sum(x*y for x, y in zip(row[:-1], middle)) % P == row[-1]
                               for row in matrix)}
            assert got == expected
            # Root change is exactly negation of the entire B prefix.
            other, _, _ = solve_prefix(degree, sigma, a, b, 8)
            transformed, _, _ = solve_prefix(degree, -sigma, a, tuple(-x for x in b), 5)
            one = set(enumerate_solutions(degree, sigma, other, 8)) if other is not None else set()
            two = set(enumerate_solutions(degree, -sigma, transformed, 5)) if transformed is not None else set()
            assert one == two


def independent_rank(matrix, size):
    basis = {}
    consistent = True
    for original in matrix:
        row = original[:]
        while any(row[:size]):
            pivot = max(j for j in range(size) if row[j])
            if pivot not in basis:
                inverse = pow(row[pivot], -1, P)
                basis[pivot] = [x*inverse % P for x in row]
                break
            factor = row[pivot]
            row = [(x-factor*y) % P for x, y in zip(row, basis[pivot])]
        else:
            consistent &= row[-1] == 0
    return size-len(basis), consistent


def certify_languages(degrees):
    from deflate import pair_from_quads
    admitted = degrees[-1]['admitted_filters']
    assert degrees[-1]['degree'] == 8 and len(admitted) == 4
    assert all(not d['admitted_filters'] for d in degrees[:-1])
    expected = (1, 3, 5, 4, 5, 10, 12, 2, 5)
    reciprocal = tuple(x * pow(expected[-1], -1, P) % P for x in reversed(expected))
    alternating = lambda w: tuple(x * (-1 if j % 2 else 1) % P for j, x in enumerate(w))
    assert {tuple(r['coefficients']) for r in admitted} == {expected, reciprocal, alternating(expected), alternating(reciprocal)}
    seed = pair_from_quads('P P P Q -P P P -Q -P P -P Q Q*'.split())
    x, y = (tuple(1-2*(mask >> j & 1) for j in range(26)) for mask in seed)
    assert all(sum(row[j]*row[j+k] for row in (x, y) for j in range(26-k)) == 0 for k in range(1, 26))
    a, b = y, tuple(reversed(x))
    verify_word(tuple(zip(a, b)), expected)
    for w in (expected, reciprocal):
        aa, bb = (a, b) if w == expected else (b, tuple(-v for v in a))
        verify_word(tuple(zip(aa, bb)), w)
        verify_word(tuple((u, -v) for u, v in zip(aa, bb)), w, 8)
    certificates = []
    for item in admitted:
        w = tuple(item['coefficients'])
        for root in (5, 8):
            initial, states, outgoing, incoming, final = automaton = L.graph(w, P, root)
            # Remove states that cannot finish, before enumerating the26-blocks.
            useful = set(final)-{initial}
            todo = list(useful)
            while todo:
                for _, state in incoming.get(todo.pop(), ()):
                    if state not in useful:
                        useful.add(state)
                        todo.append(state)
            layer = [(initial, ())]
            for _ in range(26):
                layer = [(target, word+(letter,)) for state, word in layer
                         for letter, target in outgoing[state] if target in useful]
            blocks = {word for state, word in layer if state in final}
            assert len(blocks) == 4
            prefixes = {word[:j] for word in blocks for j in range(26)}
            transitions = {state: dict(outgoing[state]) for state in states}
            pending = deque([(initial, ())]);seen = {(initial, ())}
            while pending:
                state, prefix = pending.popleft()
                assert (state in final) == (prefix == ())
                for letter in L.LETTERS:
                    target = transitions.get(state, {}).get(letter)
                    new = None if prefix is None else prefix+(letter,)
                    next_prefix = () if new in blocks else new if new in prefixes else None
                    pair = target, next_prefix
                    if pair not in seen:
                        seen.add(pair);pending.append(pair)
            first = min(blocks)
            second = min(blocks-{first, tuple((-u,-v) for u,v in first)})
            columns = [tuple(tuple((first[j][row]+sign*second[j][row])//2 for j in range(26))
                             for row in range(2)) for sign in (1,-1)]
            def corr(a,b,k):
                return sum(a[j]*b[j+k] for j in range(max(0,-k), min(len(a),len(b)-k)))
            for k in range(-25,26):
                for i in range(2):
                    assert sum(corr(a,a,k) for a in columns[i]) == (26 if k==0 else 0)
                assert sum(corr(a,b,k) for a,b in zip(*columns)) == 0
            record = dict(coefficients=w, root=root, blocks=4, product_states=len(seen), gram=26)
            certificates.append(record)
            print(json.dumps(dict(type='seed_language_certificate', **record)), flush=True)
    assert len(certificates) == 8
    return certificates


def audit_degree(degree, args, clock, aggregate_states):
    counters = Counter()
    nullities, inconsistent_nullities = Counter(), Counter()
    filters = set()
    expected = 1 << (2*degree-1)
    began = time.monotonic()
    for seed in range(expected):
        if time.monotonic()-clock > args.seconds_cap:
            raise RuntimeError('elapsed-time cap during prefix enumeration')
        sigma, a, b = prefix(seed, degree)
        space, nullity, matrix = solve_prefix(degree, sigma, a, b)
        if nullity:
            assert independent_rank(matrix, degree-1) == (nullity, space is not None)
        counters['prefixes'] += 1
        if space is None:
            counters['inconsistent'] += 1
            inconsistent_nullities[nullity] += 1
            continue
        nullities[nullity] += 1
        counters['consistent'] += 1
        count = P**nullity
        if count > args.space_cap:
            raise RuntimeError(f'prefix affine-space cap at degree{degree}, seed{seed}, nullity{nullity}')
        counters['prefix_solutions'] += count
        solutions = set(enumerate_solutions(degree, sigma, space))
        assert len(solutions) == count
        assert all(all(sum(x*y for x,y in zip(row[:-1],w[1:-1])) % P == row[-1]
                       for row in matrix) for w in solutions)
        filters.update(solutions)
        if len(filters) > args.filter_cap:
            raise RuntimeError('unique-filter cap')
    assert counters['prefixes'] == expected
    prefix_seconds = time.monotonic()-began
    content = ''.join(','.join(map(str, w))+'\n' for w in sorted(filters))
    phase = dict(type='prefixes', degree=degree, root=ROOT, **counters,
                 consistent_nullities=dict(sorted(nullities.items())),
                 inconsistent_nullities=dict(sorted(inconsistent_nullities.items())),
                 unique_filters=len(filters), filter_sha256=sha256(content.encode()).hexdigest(),
                 seconds=prefix_seconds)
    print(json.dumps(phase), flush=True)
    admitted, total_states, maximum_states = [], 0, 0
    began = time.monotonic()
    for index, w in enumerate(sorted(filters)):
        if time.monotonic()-clock > args.seconds_cap:
            raise RuntimeError(f'elapsed-time cap during degree{degree} DFA{index}')
        automaton = L.graph(w, P, ROOT)
        count = len(automaton[1])
        total_states += count
        aggregate_states += count
        maximum_states = max(maximum_states, count)
        if aggregate_states > args.state_cap:
            raise RuntimeError('aggregate DFA-state cap')
        word = shortest_word(automaton)
        if word is not None:
            verify_word(word, w)
            # Check the other root by explicit binary-row negation.
            other_word = tuple((a, -b) for a, b in word)
            verify_word(other_word, w, 8)
            record = dict(coefficients=w, shortest_length=len(word),
                          A=''.join('+' if a==1 else '-' for a, _ in word),
                          B=''.join('+' if b==1 else '-' for _, b in word), states=count)
            admitted.append(record)
            print(json.dumps(dict(type='admitted_filter', degree=degree, **record)), flush=True)
    phase.update(type='degree_complete', dfa_states=total_states, maximum_dfa_states=maximum_states,
                 admitted_filters=admitted, dfa_seconds=time.monotonic()-began)
    print(json.dumps(phase), flush=True)
    return phase, aggregate_states


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--max-degree', type=int, default=8)
    cli.add_argument('--space-cap', type=int, default=100000)
    cli.add_argument('--filter-cap', type=int, default=200000)
    cli.add_argument('--state-cap', type=int, default=5000000)
    cli.add_argument('--seconds-cap', type=float, default=120)
    cli.add_argument('--output', type=Path)
    args = cli.parse_args()
    if not 1 <= args.max_degree <= 8:
        cli.error('degree must lie in1..8')
    self_test()
    clock = time.monotonic()
    results, states = [], 0
    try:
        for degree in range(1, args.max_degree+1):
            result, states = audit_degree(degree, args, clock, states)
            results.append(result)
    except RuntimeError as error:
        report = dict(type='capped', reason=str(error), completed_degrees=results,
                      elapsed=time.monotonic()-clock)
        print(json.dumps(report), flush=True)
        if args.output:
            args.output.write_text(json.dumps(report, indent=2)+'\n')
        raise SystemExit(1)
    languages = certify_languages(results) if args.max_degree == 8 else []
    report = dict(type='complete', field=P, root=ROOT, root8_equivalence='B -> -B',
                  seed_languages=languages,
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  degrees=results, elapsed=time.monotonic()-clock)
    if args.output:
        args.output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(dict(type='complete', maximum_degree=args.max_degree,
                          admitted_by_degree={r['degree']:len(r['admitted_filters']) for r in results},
                          elapsed=report['elapsed'])), flush=True)


if __name__ == '__main__':
    main()
