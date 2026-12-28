"""A reachable competing triple in the abstract comparison game.

The integers are virtual logarithmic weights. This example tests the
stopping rules. It makes no assertion about the minimum cherry counts
of a particular realization of the formal slots by Boolean functions.
"""
from itertools import product
import json

from frozen import G, A, B, C, H, K, F, L, J, U, SUPPORT, answer, require

FIRST = (A, C)
GUARDS = (8, 9, 10, 11)
ADDRESS = tuple(range(12, 17))
DATA = tuple(range(12))
TESTS = {**SUPPORT, **{16+(1 << i): (8+i,) for i in range(4)}}
R = 1 << 40
GAP = 300


def table(index, bits):
    if index >= 16:
        if index.bit_count() == 2:
            return bits[TESTS[index][0]]
        return int(index.bit_count() > 2)
    return answer(index, bits)


def order(x):
    """The comparison before address inspection. Only earlier replies matter."""
    asked = set(FIRST)
    yield from FIRST
    if x[A] == x[C]:
        extra = (L if x[A] else F, B)
        asked.update(extra)
        yield from extra
        if x[B] == x[A]:
            asked.update(GUARDS)
            yield from GUARDS
    yield from ADDRESS
    index = sum(x[j] << i for i, j in enumerate(ADDRESS))
    for j in TESTS.get(index, ()):
        # When both partners agree, the majority ignores G.
        if j == G and x[A] == x[B] == x[C]:
            continue
        if j not in asked:
            yield j


def price(r):
    w = r+2
    d = w+5
    residual = R-w
    total = residual-GAP
    e = [R-d, 1, r, 1, total//2, total-total//2, 1, 1]+[49]*4
    require(1+d <= R//(8*50000) and max(e[1:]) <= R-R//8, 'scale')
    return d, residual, e


def cases():
    """Check all words, including the actual prefixes and the live inequality."""
    trials = [price(r) for r in (1022, 65534, 1048574)]
    seen = {}
    count = 0
    truth = bytearray(1 << 17)
    for i in range(32):
        suffix = tuple((i >> j) & 1 for j in range(5))
        for bits in product((0, 1), repeat=12):
            x = bits+suffix
            path = tuple(order(x))
            require(len(path) == len(set(path)), 'query repeated')
            if (path, i) not in seen:
                for _, _, e in trials:
                    # Every address probe predicts zero. This stronger
                    # final bound also certifies every live prefix.
                    require(sum(e[j] for j in path if j < 12)+i.bit_count() <= R,
                            f'comparison capacity on {path}, address {i}')
                seen[path, i] = True
            require(table(i, bits) == table(i, [x[j] if j in path else 0 for j in DATA]),
                    'comparison output')
            truth[(i << 12) | sum(b << j for j, b in enumerate(bits))] = table(i, bits)
            count += 1
    for x, b in enumerate(truth):
        if b:
            require(all(truth[x | (1 << j)] for j in range(17)), 'not increasing')
    return count, len(seen)


def possible(record):
    return {i for i in range(32)
            if all(i >> (j-12) & 1 == a for j, a in record.items() if j in ADDRESS)}


def uses_group(record):
    for i in possible(record):
        if G in TESTS.get(i, ()):
            a, b = TESTS[i][1:]
            if a not in record or b not in record or record[a] != record[b]:
                return True
    return False


def prepare():
    # At the two active addresses both orientations occur on each
    # of the two majority pairs. There are no light data or pins.
    edges = {(i, j) for addr in range(32) if G in TESTS.get(addr, ())
             for i, j in (TESTS[addr][1:], TESTS[addr][1:][::-1])}
    common = {i for i, _ in edges} & {j for _, j in edges}
    require(common == U, 'wrong conflict set')
    kept = {}
    # Matching scan, four category words, two graph words and two stops.
    for b in (0, 0, 0, 1, 1, 0, 1, 0, 1):
        x = [b]*17
        x[G] = 1-b
        require(all(table(i, x) == table(i, [b]*12) for i in (3, 5)), 'exposure')
        record = []
        for j in order(x):
            require(j in DATA, 'early control question')
            record.append(j)
            if common.issubset(record):
                break
        require(len(record) == 4 and record[-1] == B, 'wrong stop')
        kept[b] = tuple(record)
    require(kept[0] != kept[1], 'identical retained paths')
    return kept


def experiment(q, kept, weights, residual, record, index):
    # The simulations use original profiles. Only control probes
    # enter the common record, even after real data have been bought.
    stopped, examined, hit = 0, 0, set()
    upper = {j for j in DATA if j != G and j not in U and weights[j] > q}
    for b in (0, 1):
        for replies in product((0, 1), repeat=3):
            x = [b]*12+[(index >> j) & 1 for j in range(5)]
            x[G] = 1-b
            path = order(x)
            require(tuple(next(path) for _ in kept[b]) == kept[b], 'lost prefix')
            history, errors = [], 0
            for j in path:
                if j in upper:
                    if len(history) == 3:
                        stopped += 1
                        break
                    x[j] = replies[len(history)]
                    history.append(j)
                if j in ADDRESS:
                    require(record.setdefault(j, x[j]) == x[j], 'control changed')
                    errors += x[j]
                    require(errors < 4*q+2, 'unexpected control cutoff')
            else:
                examined += 1
                # On the only completed runs there are exactly two uppers.
                require(set(history) == J, 'other passing set')
                if sum(weights[j] for j in history) >= residual-4*q:
                    hit.add(tuple(sorted(history)))
    if hit:
        require(possible(record) == {index}, 'ambiguous final address')
        values = []
        for b in (0, 1):
            diff = 0
            for h, k in product((0, 1), repeat=2):
                x = [b]*12+[(index >> j) & 1 for j in range(5)]
                x[G], x[H], x[K] = 1-b, h, k
                path = tuple(order(x))
                require(path[:4] == kept[b] and J.issubset(path), 'bad face')
                diff += (1 if h == k else -1)*table(index, x)
            values.append(diff)
        return stopped, examined, values
    return stopped, examined, []


def check(r):
    d, residual, e = price(r)
    kept = prepare()
    q = 8*(1+d-sum(e[j] for j in U))
    require(q == 48 and sum(e[j] for j in J) == residual-GAP, 'scale error')
    # Choose preparation at the initial tie. It spends no real mistakes
    # before readiness, so the other procedure has not made any probe.
    initial = {}
    index = 6
    first = experiment(q, kept, e, residual, initial, index)
    require(first == (16, 0, []) and initial == {} and uses_group(initial),
            'readiness failed')
    paid = sum(e[j] for j in J | U)
    require(paid == R-GAP, 'total price')
    for a in (0, 1):
        x = [0]*12+[(index >> j) & 1 for j in range(5)]
        x[A], x[C] = a, 1-a
        actual = initial.copy()
        for j in order(x):
            require(j in U or j in ADDRESS, 'unexpected data')
            actual[j] = x[j]
            if not uses_group(actual):
                break
        require(tuple(actual) == (A, C, 12) and actual[12] == 0, 'wrong real stop')
        ctrl = {j: actual[j] for j in ADDRESS if j in actual}
        second = experiment(2*q, kept, e, residual, ctrl, index)
        require(second == (0, 16, [1, 0]) and not (J | {B}).intersection(actual),
                'third position inspected or no success')
        # The true B=0 selects AND. This path can pay for the whole pair.
        x[H] = x[K] = 1
        require(x[B] == 0 and table(index, x) == 1, 'wrong final value')
    return dict(third_weight=r, retained=[kept[0], kept[1]], initial_q=q,
                first_stops=first[0], real_prefix=tuple(actual),
                remaining_addresses=sorted(possible(actual)), real_orders=2,
                later_q=2*q, later_complete=second[1], signals=second[2],
                third_free=True, paid=paid, margin=1+R-paid, coarse=1+d-2)


if __name__ == '__main__':
    words, count = cases()
    out = dict(words=words, paths_and_addresses=count,
               records=[check(r) for r in (1022, 65534, 1048574)])
    print(json.dumps(out, indent=2, sort_keys=True))
