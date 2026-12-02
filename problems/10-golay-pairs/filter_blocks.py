"""Check finite filter languages and the exact norms of their signed block columns."""
from collections import deque
from itertools import product
import low_degree as L
from deflate import pair_from_quads


def trim(poly):
    poly = list(poly)
    while poly and poly[-1] == 0:
        poly.pop()
    return tuple(poly)


def divide(a, b, p=5):
    remainder = list(trim(x % p for x in a))
    quotient = [0] * max(0, len(remainder) - len(b) + 1)
    while len(remainder) >= len(b):
        shift = len(remainder) - len(b)
        value = remainder[-1] * pow(b[-1], -1, p) % p
        quotient[shift] = value
        for j, coefficient in enumerate(b):
            remainder[j+shift] = (remainder[j+shift] - value * coefficient) % p
        remainder = list(trim(remainder))
    return trim(quotient), tuple(remainder)


def gcd(a, b, p=5):
    a, b = trim(x % p for x in a), trim(x % p for x in b)
    while b:
        a, b = b, divide(a, b, p)[1]
    return tuple(x * pow(a[-1], -1, p) % p for x in a)


def correlation(a, b, lag):
    return sum(a[j] * b[j+lag]
               for j in range(max(0, -lag), min(len(a), len(b)-lag)))


def golay(a, b):
    assert len(a) == len(b) > 0 and all(abs(x) == 1 for row in (a, b) for x in row)
    assert all(correlation(a, a, k) + correlation(b, b, k) == 0
               for k in range(1, len(a)))


def blocks_and_equivalence(automaton, width):
    initial, states, outgoing, _, final = automaton
    layer = [(initial, ())]
    for _ in range(width):
        layer = [(target, word + (letter,)) for state, word in layer
                 for letter, target in outgoing[state]]
    blocks = {word for state, word in layer if state in final}
    assert len(blocks) == 4
    prefixes = {word[:j] for word in blocks for j in range(width)}
    transitions = {state: dict(outgoing[state]) for state in states}
    # Totalize both deterministic automata by adjoining the dead state None.
    pending = deque([(initial, ())])
    seen = {(initial, ())}
    while pending:
        state, prefix = pending.popleft()
        assert (state in final) == (prefix == ())
        for letter in L.LETTERS:
            target = transitions.get(state, {}).get(letter)
            extended = None if prefix is None else prefix + (letter,)
            next_prefix = (() if extended in blocks else
                           extended if extended in prefixes else None)
            pair = target, next_prefix
            if pair not in seen:
                seen.add(pair)
                pending.append(pair)
    return blocks, len(seen)


def columns(blocks, width):
    first = min(blocks)
    negative = tuple((-a, -b) for a, b in first)
    second = min(blocks - {first, negative})
    u = tuple(tuple((first[j][row] + second[j][row]) // 2 for j in range(width))
              for row in range(2))
    v = tuple(tuple((first[j][row] - second[j][row]) // 2 for j in range(width))
              for row in range(2))
    assert blocks == {tuple((e*u[0][j] + f*v[0][j], e*u[1][j] + f*v[1][j])
                                 for j in range(width)) for e, f in product((-1, 1), repeat=2)}
    for j in range(width):
        for row in range(2):
            assert abs(u[row][j]) + abs(v[row][j]) == 1
    for lag in range(1 - width, width):
        assert sum(correlation(a, a, lag) for a in u) == (width if lag == 0 else 0)
        assert sum(correlation(a, a, lag) for a in v) == (width if lag == 0 else 0)
        assert sum(correlation(a, b, lag) for a, b in zip(u, v)) == 0
    return u, v


def control_pairs():
    yield 1, 'constant', (1,), (1,)
    yield 2, 'length2', (1, 1), (1, -1)
    for m, name, spec in (
        (10, 'length10-first', 'P P -P Q Q*'),
        (10, 'length10-second', 'P Q -Q* P* Q'),
        (26, 'length26', 'P P P Q -P P P -Q -P P -P Q Q*'),
    ):
        a, b = pair_from_quads(spec.split())
        yield m, name, tuple(1-2*(a >> j & 1) for j in range(m)), tuple(1-2*(b >> j & 1) for j in range(m))
