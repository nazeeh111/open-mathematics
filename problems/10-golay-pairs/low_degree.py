"""Finite all-length checks for degree-two/three prime-factor filters.

Standard-library exact arithmetic. No length cutoff or benchmark data is used.
Run python3 low_degree.py. A second, bottom-up automaton verifies every result.
"""
from collections import deque
from fractions import Fraction
from itertools import product
from math import lcm
import json

SIGNS = (-1, 1)
LETTERS = tuple(product(SIGNS, repeat=2))
ZERO = (0, 0)
I = (Fraction(0), Fraction(1))
ONE = (Fraction(1), Fraction(0))


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def scale(a, c):
    return a[0] * c, a[1] * c


def multiply(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def divide(a, b):
    norm = b[0] * b[0] + b[1] * b[1]
    value = multiply(a, (b[0], -b[1]))
    return Fraction(value[0], norm), Fraction(value[1], norm)


def quadratic_lifts():
    return {
        (ONE, scale(add(I, (-sigma, 0)), epsilon), scale(I, sigma))
        for sigma, epsilon in product(SIGNS, repeat=2)
    }


def cubic_lifts():
    result = set()
    for sigma, a1, b1, a2, b2 in product(SIGNS, repeat=5):
        delta = b1 - sigma * a1
        numerator = add(scale(I, b2 - sigma * a2),
                        scale(multiply((a1, -sigma), scale(I, delta)), -1))
        w1 = divide(numerator, (2, -delta))
        w2 = add(scale(multiply(I, w1), sigma), scale(I, delta))
        w = ONE, w1, w2, scale(I, sigma)
        # Explicitly verify the first three coefficient equations.
        prefix = ((1, sigma), (a1, b1), (a2, b2))
        for j in range(3):
            value = (0, 0)
            for k in range(j + 1):
                a, b = prefix[j-k]
                value = add(value, add(scale(w[3-k], a),
                                       scale(multiply(I, w[k]), -b)))
            assert value == (0, 0)
        result.add(w)
    return result


def integer_lift(w):
    denominator = lcm(*(c.denominator for v in w for c in v))
    return denominator, tuple((int(x * denominator), int(y * denominator)) for x, y in w)


def prime_factors(n):
    out = set()
    divisor = 2
    while divisor * divisor <= n:
        while n % divisor == 0:
            out.add(divisor)
            n //= divisor
        divisor += 1
    if n > 1:
        out.add(n)
    return out


def prime_bound(lifts):
    """Superset of every possible local Gaussian residual, including boundaries."""
    norms = set()
    for lift in lifts:
        _, w = integer_lift(lift)
        values = {(0, 0)}
        for reciprocal, ordinary in zip(reversed(w), w):
            choices = {(0, 0)} | {
                add(scale(reciprocal, a), scale(multiply(I, ordinary), -b))
                for a, b in LETTERS
            }
            values = {add(x, y) for x in values for y in choices}
        for x, y in values:
            assert x % 2 == y % 2 == 0
            if x or y:
                norms.add(int((x // 2) ** 2 + (y // 2) ** 2))
    primes = set().union(*(prime_factors(n) for n in norms))
    return sorted(p for p in primes if p % 4 == 1), sorted(norms)


def reduce_filter(w, p, root):
    return tuple((int(x.numerator) * pow(x.denominator, -1, p)
                  + root * int(y.numerator) * pow(y.denominator, -1, p)) % p
                 for x, y in w)


def graph(w, p, root):
    """DFA whose edges append full binary columns; zeros occur only at boundaries."""
    degree = len(w) - 1

    def step(state, letter):
        history = (letter,) + state
        value = sum(w[degree-k] * a - root * w[k] * b
                    for k, (a, b) in enumerate(history)) % p
        return None if value else history[:degree]

    initial = (ZERO,) * degree
    pending, states = deque([initial]), {initial}
    outgoing, incoming = {}, {}
    while pending:
        state = pending.popleft()
        outgoing[state] = []
        for letter in LETTERS:
            target = step(state, letter)
            if target is None:
                continue
            outgoing[state].append((letter, target))
            incoming.setdefault(target, []).append((letter, state))
            if target not in states:
                states.add(target)
                pending.append(target)
    final = set()
    for state in states:
        target = state
        for _ in range(degree):
            target = step(target, ZERO)
            if target is None:
                break
        if target is not None:
            final.add(state)
    return initial, states, outgoing, incoming, final


def agreement(letter):
    return letter[0] * letter[1]


def paired_bfs(automaton, minimum_pairs):
    initial, _, outgoing, incoming, final = automaton
    starts = [(initial, end, 0) for end in final]
    pending = deque(starts)
    previous = {state: None for state in starts}
    while pending:
        left, right, length = state = pending.popleft()
        if left == right and length == minimum_pairs:
            left_word, right_word = [], []
            while previous[state] is not None:
                state, a, b = previous[state]
                left_word.append(a)
                right_word.append(b)
            return list(reversed(left_word)) + right_word, len(previous)
        for a, new_left in outgoing[left]:
            for b, new_right in incoming.get(right, ()):
                if agreement(a) != -agreement(b):
                    continue
                target = new_left, new_right, min(length + 1, minimum_pairs)
                if target not in previous:
                    previous[target] = state, a, b
                    pending.append(target)
    return None, len(previous)


def paired_bottom_up(automaton, minimum_pairs):
    """Independent center-out fixed point, followed by minimum-length wrapping."""
    initial, states, outgoing, incoming, final = automaton

    def wraps(inner):
        left, right = inner
        return {
            (new_left, new_right)
            for a, new_left in incoming.get(left, ())
            for b, new_right in outgoing[right]
            if agreement(a) == -agreement(b)
        }

    relation = {(state, state) for state in states}
    pending = deque(relation)
    while pending:
        for target in wraps(pending.popleft()):
            if target not in relation:
                relation.add(target)
                pending.append(target)
    for _ in range(minimum_pairs):
        relation = set().union(*(wraps(state) for state in relation)) if relation else set()
    return any((initial, end) in relation for end in final)


def verify_word(word, w, p, root):
    degree = len(w) - 1
    assert len(word) >= degree + 1 and len(word) % 2 == 0
    assert all(agreement(word[j]) == -agreement(word[-1-j]) for j in range(len(word)))
    for j in range(len(word) + degree):
        value = sum(w[degree-k] * word[j-k][0] - root * w[k] * word[j-k][1]
                    for k in range(degree + 1) if 0 <= j-k < len(word))
        assert value % p == 0


def check_degree(degree, lifts, expected_primes):
    primes, norms = prime_bound(lifts)
    assert primes == expected_primes
    assert all(integer_lift(w)[0] in (1, 2) for w in lifts)
    print(json.dumps(dict(type='prime_bound', degree=degree, gaussian_lifts=len(lifts),
                          half_residual_norms=norms, primes=primes)), flush=True)
    for p in primes:
        for root in range(1, p):
            if root * root % p != p - 1:
                continue
            filters = {reduce_filter(w, p, root) for w in lifts}
            # Binomials are already excluded by the analytic endpoint argument.
            filters = {w for w in filters if any(w[1:-1])}
            for w in sorted(filters):
                automaton = graph(w, p, root)
                # The finite graph actually excludes every positive word,
                # even without the mirror constraint used by the two checks below.
                assert automaton[4] == {automaton[0]}
                minimum_pairs = (degree + 2) // 2
                word, explored = paired_bfs(automaton, minimum_pairs)
                bottom_up = paired_bottom_up(automaton, minimum_pairs)
                assert (word is not None) == bottom_up
                if word is not None:
                    verify_word(word, w, p, root)
                    raise AssertionError(('unexpected low-degree word', degree, p, root, w, word))
                print(json.dumps(dict(type='excluded_filter', degree=degree, prime=p, root=root,
                                      coefficients=w, states=len(automaton[1]),
                                      accepting_states=len(automaton[4]), nonempty_accepting_states=0,
                                      paired_states=explored)), flush=True)


def control():
    # Borwein--Ferguson first length-10 seed, same pair as P P -P Q Q*.
    x = [1 if c == '+' else -1 for c in '++-+-+--++']
    y = [1 if c == '+' else -1 for c in '++-+++++--']
    # Its monic gcd is (3,4,0,3,1) mod5. Scale its constant to one.
    w, p, root = (1, 3, 0, 1, 2), 5, 2
    published = list(zip(y, reversed(x)))  # A=Y, B=X*, appropriate for W=g.
    verify_word(published, w, p, root)
    automaton = graph(w, p, root)
    word, explored = paired_bfs(automaton, 3)
    assert word is not None and paired_bottom_up(automaton, 3)
    verify_word(word, w, p, root)
    assert len(word) == 10
    assert all(sum(a[j] * a[j+k] for a in zip(*word) for j in range(len(word)-k)) == 0
               for k in range(1, len(word)))
    print(json.dumps(dict(type='degree_four_positive_control', prime=p, root=root,
                          coefficients=w, witness_length=len(word),
                          published_seed_verified=True, paired_states=explored)), flush=True)


def main():
    check_degree(2, quadratic_lifts(), [5])
    check_degree(3, cubic_lifts(), [5, 13, 17])
    control()
    print(json.dumps(dict(type='complete', conclusion='degrees two and three excluded for every odd prime divisor; degree four control passes')))


if __name__ == '__main__':
    main()
