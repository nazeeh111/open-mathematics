"""Stress probes at a large overlapping gate without constructing its truth table."""
from argparse import ArgumentParser

import guards
import slot_search as ss
from trees import demand
from verify_pair_votes import emit


def trial(length, missed=-1, trigger=-1, high=1, *, early=True):
    # y * AND(v_j) OR (v_1 x_1) OR ... OR (v_m x_m).
    # The logical slot y stands for majority of three independent bits.
    vs = [1 << (2*j) for j in range(length)]
    xs = [v << 1 for v in vs]
    y = 1 << (2*length)
    full = sum(vs)
    high_plan = ss.Plan(None, 6)
    slots = {i: ss.direct(((i, None),)) for i in vs+xs}
    slots[y] = high_plan
    rows = tuple(a | b for a, b in zip(vs, xs))+(full | y,)
    ones = (full if missed < 0 else full ^ vs[missed]) | (0 if trigger < 0 else xs[trigger])
    seen = set()
    raw = errors = calls = peak = 0

    def read(i, prediction):
        nonlocal raw, errors, calls, peak
        demand(i not in seen, 'repeated test')
        seen.add(i)
        if i is high_plan:
            calls += 1
            return high
        raw += 1
        b = int(bool(i & ones))
        errors += prediction != b
        peak = max(peak, 4*errors-raw)
        return b

    trace = []
    threshold = 128 * 2**3 if early else 2*length
    # This directly executes the same local policy the learner expands.
    answer = guards.strategy(rows, slots, y, 1, threshold, trace=trace)(read)
    oracle = int((missed < 0 and high) or (trigger >= 0 and trigger != missed))
    demand(answer == oracle, 'gate semantics')
    voted = any(k == 'guard' for k, *_ in trace)
    demand(voted == (length > 1024 and early), 'guard threshold')
    return dict(length=length, missed=missed, trigger=trigger, policy=early,
                high=high, value=answer, probes=raw, wrong=errors, debit=4*errors-raw,
                peak=peak, calls=calls, voted=voted)


def run(m):
    for a in (False, True):
        for failed, x, y in ((-1, -1, 1), (-1, -1, 0), (-1, m-1, 1),
                             (0, -1, 1), (m-1, m-1, 1), (m//2, m-1, 0)):
            result = trial(m, failed, x, y, early=a)
            if failed < 0 and x < 0:
                demand(result['wrong'] == (0 if a and m > 1024 else m),
                       'unguarded comparison')
            emit(**result)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--length', type=int, default=1025)
    args = parser.parse_args()
    run(args.length)
