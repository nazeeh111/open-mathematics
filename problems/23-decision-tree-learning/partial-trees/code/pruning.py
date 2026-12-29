"""The rank-budget version of BLQT pruning in Proposition 5.4.

The minimized losses are joint probabilities relative to one terminal
face. They must not be renormalized separately at sibling nodes.
"""
from collections import Counter

from sampling import positions


def best(limits, view, base, fixed_ones, *, log=None):
    """Return the best pair (estimated loss, tree), or None if over the cap."""
    theta = limits.eps/(64*limits.r)
    cap = 2*limits.r/theta
    full = (1 << limits.n)-1
    stats = Counter() if log is None else log
    _, mass = view(base, fixed_ones)
    cache = {}
    choices = {}

    def fit(pinned, ones, rank):
        key = pinned, ones, rank
        if key in cache:
            return cache[key]
        stats['states'] += 1
        no = mass(pinned, ones, True)
        yes = mass(pinned, ones, False)
        answer = (no, False) if no <= yes else (yes, True)
        # Zero empirical loss is already minimal.
        if answer[0] and rank > 0 and pinned.bit_count() < limits.depth:
            name = pinned, ones
            if name not in choices:
                active = base | pinned
                score, _ = view(active, fixed_ones | ones)
                chosen = [i for i in positions(full ^ active) if score(i) >= 2*theta]
                choices[name] = chosen if len(chosen) <= cap else None
                stats['screened'] += (full ^ active).bit_count()-len(chosen)
            if choices[name] is None:
                stats['over_cap'] += 1
                cache[key] = None
                return None
            for i in choices[name]:
                for a, b in ((rank-1, rank), (rank, rank-1)):
                    lo = yield fit(pinned | i, ones, a)
                    if lo is None or lo[0] >= answer[0]:
                        continue
                    hi = yield fit(pinned | i, ones | i, b)
                    if hi is not None and lo[0]+hi[0] < answer[0]:
                        answer = lo[0]+hi[0], (i, lo[1], hi[1])
        cache[key] = answer
        return answer

    frames = [fit(0, 0, limits.r)]
    result = None
    while frames:
        try:
            frames.append(frames[-1].send(result))
            result = None
        except StopIteration as end:
            result = end.value
            frames.pop()
    return result


def terminal(limits, view, base, fixed_ones, log):
    answer = best(limits, view, base, fixed_ones, log=log)
    if answer is None or 2*answer[0] > limits.eps:
        return None
    return answer[1]
