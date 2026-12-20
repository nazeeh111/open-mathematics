"""Exact validation of adaptive probability and charging on small histories.

Cell and stage numbers in the program start at zero. We deliberately use
interleaved observations, repeated queries, a variable stopping rule and
different hypothetical old addresses at late stages.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json


def history(raw):
    # Two copies of four cells. Low eight bits are the first bits of
    # the cells. Expose some second bits before any parity forecasts.
    next_stage, records, log = [0, 0], {}, []
    known = pins = 0
    state, bets, failed, hits, stake = 1, 0, 0, 0, 1
    for step in range(8):
        if step >= 5 and state % 11 == 0:
            break
        cell = (state + 3*step) % 8
        j = cell + 8*(state % 3 == 0)
        # A raw tree can repeat a query. Disclosures are not tree pins.
        for _ in range(1+(state % 5 == 0)):
            bit = (raw >> j) & 1
            pins |= 1 << j
            known |= 1 << j
            log.append((j, bit))
        state = (13*state + 37*bit + j + 1) % 127
        copy = state & 1
        if next_stage[copy] == 4:
            copy ^= 1
        s = next_stage[copy]
        idx = 4*copy+s
        # Decisions through here use only past answers.
        pred = (state >> 1) & 1
        use = (state % 6 != 2 and
               (known & (257 << idx)) != (257 << idx))
        parity = ((raw ^ (raw >> 8)) >> idx) & 1
        if use:
            bets += 1
            failed += pred != parity
            # One fixed description uses H=2, endpoint 3 and older
            # record 0 in each copy. Each earlier vertex fixes a word.
            if 1 <= s <= 2 and (copy, 0) in records:
                hits += 1
                stake *= 2*int(parity == ((records[copy, 0] >> s) & 1))
            records[copy, s] = state
        known |= 257 << idx
        next_stage[copy] += 1
        state = (7*state + 19*parity + 2*copy) % 127
    return bets, failed, hits, stake, pins.bit_count(), len(log)


def wagers(c):
    outcomes = Counter(history(raw) for raw in range(1 << 16))
    prediction, search, event = Fraction(0), 0, 0
    for (f, j, m, capital, pins, asks), count in outcomes.items():
        prediction += count*Fraction(4, 3)**f / (2**j)
        search += count*capital
        if m >= 3 and capital:
            event += count
        c["histories_with_repetitions"] += count*(asks > pins)
        c["histories_with_two_misses"] += count*(j == 2)
    assert prediction == search == (1 << 16)
    assert 0 < 8*event <= (1 << 16)
    c.update({"uniform_inputs": 1 << 16, "total_mistake_weight": int(prediction),
              "total_match_weight": search, "at_least_three_all_correct": event})


def windows(c):
    # Every possible choice of spoiled end points and history of forecasts.
    for h in range(1, 8):
        for mask in range(1 << 11):
            events = [j for j in range(11) if mask >> j & 1]
            sparse = [j for j in events if j >= h and
                      sum(j-h <= i < j for i in events) < 2]
            assert len(sparse) <= 2*((11+h-1)//h)
            selected = []
            for j in events:
                if not selected or j-selected[-1] >= h:
                    selected.append(j)
            assert len(events) <= h*len(selected)
            used = [i for j in selected for i in range(j-h, j)]
            assert len(used) == len(set(used))
            c["window_packings"] += 1

    # A vertex p can be lost at i exactly when it is outside the actual
    # child. Test all older-vertex paths up to depth six.
    for y, p in product(range(64), repeat=2):
        for i, j in combinations(range(7), 2):
            if not ((y ^ p) >> i & 1):
                continue
            for h in (1, 2, 3, 4):
                suffix = ((1 << j)-1) ^ ((1 << max(0, j-h))-1)
                if (y ^ p) & suffix:
                    continue
                assert j-i > h
                c["possible_far_collisions"] += 1


def raw_cost(c):
    for views in product(range(4), repeat=5):
        for mask in range(16):
            pins = {i for i in range(4) if mask >> i & 1}
            seen, repeated, distinct = set(), 0, 0
            for bit in views:
                repeated += bit in seen
                distinct += bit not in seen and bit in pins
                seen.add(bit)
            flagged = sum(bit in pins for bit in views)
            assert distinct <= len(pins) and flagged <= distinct + repeated
            c["repeat_histories"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    counts = Counter()
    wagers(counts)
    windows(counts)
    raw_cost(counts)
    print(json.dumps(counts, indent=2, sort_keys=True))
