"""Emit exact child scores and truth counts for the five-row demonstration.

Run with Python 3.10 or later. JSON integers that could overflow a
JavaScript number are given as decimal strings.
"""
from json import dumps

from pair_votes import Oracle, counts, elementary, prime_records, split, survive
from trees import bits, demand
from verify_tribe_votes import blocks, complete


def calculate():
    parts = blocks(3, 5)
    full = (1 << 15)-1
    free = full ^ 3
    original = complete(3, 5)
    def lamp(x):
        return int(any(x & p == p for p in parts))
    oracle = Oracle(15, 4**5, lamp)
    results = {}
    for lo in range(4):
        hi = lo | free
        raw = survive(survive(original, 1, lo & 1), 2, lo >> 1)
        lit = sum(lamp(w | lo) for w in range(0, full+1, 4))
        essential = sum(i for i in bits(free) if any(lamp(w | lo) != lamp((w | lo) ^ i)
                                                     for w in range(0, full+1, 4)))
        for clean in (0, 1):
            rows = prime_records(raw, lo, hi, oracle) if clean else raw
            for order in range(1, 13):
                cost, bit, answer = split(rows, free, order)
                choices = [[str(elementary(counts(survive(rows, i, b)), order))
                            for b in (0,1)] for i in (4,8)]
                demand(bit in (4,8) and int(choices[bit//4-1][answer]) == cost, 'choice')
                key = str(lo & 1)+str(lo >> 1)+'-'+str(clean)+'-'+str(order)
                results[key] = dict(rows=len(rows), total=str(elementary(counts(rows), order)),
                                    bit=bit, answer=answer, scores=choices,
                                    relevant=bool(essential & 4), lit=lit)
    return results


if __name__ == '__main__':
    print(dumps(calculate(), sort_keys=True))
