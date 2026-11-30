"""Generate degree-two Boolean certificates for the signs of a selector pair.

Input is the canonical seed/S/T TSV. Each output JSON row gives the selected
lag equations. A parity multiplier of -1 denotes the constant one.
"""
import argparse
from itertools import combinations
import json
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def certificate(n, s, t, *, implications=None):
    """Return a contradiction, or trace requested affine consequences.

    Each optional target is (constant_bit, iterable_of_original_positions).
    Only use this mode when the unrestricted quadratic space is consistent.
    """
    if n <= 1 or s >> n or t >> n or min(s, t) < 0:
        raise ValueError("selector outside the requested width")
    occupied = list(bits(s))
    variables = {x: i + 1 for i, x in enumerate(occupied)}
    pairs = {pair: j for j, pair in enumerate(combinations(occupied, 2), len(occupied) + 1)}
    u, v = s & ~t, s & t
    linear = []
    lags = []
    for k in range(1, n):
        starts = (u & (u >> k)) | (v & (v >> k))
        if not starts:
            continue
        if starts.bit_count() % 2:
            raise ValueError("odd number of products in lag equation")
        target = starts.bit_count() // 2
        odd_degree = starts ^ (starts << k)
        row = (target & 1) | sum(1 << variables[x] for x in bits(odd_degree))
        linear.append((k, row))
        lags.append((k, starts, target))

    basis = {}
    labels = []

    def insert(row, term):
        trace = 1 << len(labels)
        labels.append(term)
        while row > 1:
            p = row.bit_length() - 1
            if p not in basis:
                basis[p] = row, trace
                return None
            other, history = basis[p]
            row ^= other
            trace ^= history
        if row == 0:
            return None
        terms = [labels[j] for j in bits(trace)]
        return {"second_lags": [k for k, i in terms if i is None],
                "parity_terms": [[k, i] for k, i in terms if i is not None]}

    # Use the less expensive ordinary parity certificates whenever possible.
    for k, row in linear:
        answer = insert(row, (k, -1))
        if answer is not None:
            if implications is not None:
                raise ValueError("implication mode requires a consistent row space")
            return answer
    for k, row in linear:
        if not row:
            continue
        for x in occupied:
            prod = (row & 1) << variables[x]
            for i in bits(row & ~1):
                y = occupied[i - 1]
                j = variables[x] if x == y else pairs[min(x, y), max(x, y)]
                prod ^= 1 << j
            answer = insert(prod, (k, x))
            if answer is not None:
                if implications is not None:
                    raise ValueError("implication mode requires a consistent row space")
                return answer
    for k, starts, target in lags:
        # Weight-zero, one and two evaluations recover every coefficient.
        def second(point):
            negatives = ((point ^ (point >> k)) & starts).bit_count()
            return ((negatives ^ target) >> 1) & 1

        c = second(0)
        coeff = {x: second(1 << x) ^ c for x in occupied}
        row = c | sum(coeff[x] << variables[x] for x in occupied)
        for (x, y), j in pairs.items():
            row |= (second((1 << x) | (1 << y)) ^ c ^ coeff[x] ^ coeff[y]) << j
        answer = insert(row, (k, None))
        if answer is not None:
            if implications is not None:
                raise ValueError("implication mode requires a consistent row space")
            return answer
    if implications is not None:
        answers = []
        for constant,indices in implications:
            if constant not in (0,1):
                raise ValueError("expected a binary constant")
            row = constant
            for j in indices:
                if j not in variables:
                    raise ValueError("target refers to an unoccupied sign")
                row ^= 1 << variables[j]
            trace = 0
            while row:
                pivot = row.bit_length()-1
                if pivot not in basis:
                    answers.append(None)
                    break
                other,history = basis[pivot]
                row ^= other
                trace ^= history
            else:
                terms = [labels[j] for j in bits(trace)]
                answers.append({
                    "second_lags":[k for k,i in terms if i is None],
                    "parity_terms":[[k,i] for k,i in terms if i is not None],
                })
        return answers
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    for line in sys.stdin:
        seed, s, t = line.split()[:3]
        result = certificate(args.n, int(s, 16), int(t, 16))
        print(json.dumps({"seed": int(seed), "s": s, "t": t, "certificate": result}))
