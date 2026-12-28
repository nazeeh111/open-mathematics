"""Separate two partial lists on a pinned face, to a common horizon."""
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[2]
for folder in ('hierarchies', 'weighted-gates', 'gate-rank', 'three-inputs'):
    root = str(BASE / folder / 'code')
    if root not in sys.path:
        sys.path.insert(0, root)

from core import bits, run
from scheduler import Plan, Probe, cheap
from sampling import check


def value(pair, x):
    if any(not x & n for n in pair[0]):
        return False
    if any(x & p == p for p in pair[1]):
        return True
    return None


def signed(pair):
    return tuple((bool(b), p) for b in (0, 1) for p in pair[b])


def as_list(pair, area):
    """An exact list must agree with both sets of primes.

    A chain for a lower endpoint alone need not serve as a test for a
    partial problem. The two lists must coincide with its complete rows.
    """
    out = []
    free = area
    pending = [set(rows) for rows in pair]
    while free:
        move = None
        for b in (0, 1):
            for i in sorted(pending[b]):
                if i and not i & (i-1):
                    move = i, b
                    break
            if move:
                break
        if move is None:
            return None
        i, b = move
        if not all(i & p for p in pending[1-b]):
            return None
        out.append((i, bool(b) if free != i else None))
        free ^= i
        pending[b].discard(i)
        pending[1-b] = {q ^ i for q in pending[1-b]}
    if not ((pending[0] == {0} and not pending[1]) or
            (pending[1] == {0} and not pending[0])):
        return None
    result = cheap(area, tuple(out))
    result.terms = signed(pair)
    return result


def attempt(pair, area, major, z, horizon, log, limit, rank_cap=None):
    """First successful rank, including the zero-rank trial.

    The work cap corresponds to (m+2)^j <= 2^limit. Check this with
    integers. Recursive calls are trampolined by core.run.
    """
    check(0 < area and not (major & ~area or z & ~(area ^ major)), 'bad face')

    def solve(free, high, life, budget):
        log['rank_calls'] += 1
        if not any((high | free) & p == p for p in pair[1]):
            return False
        if not any(not high & p for p in pair[0]):
            return True
        if not life:
            return None
        if not budget:
            return FAIL
        for i in bits(free):
            for b in (0, 1):
                first = yield solve(free ^ i, high | b*i, life-1, budget-1)
                if first is FAIL:
                    continue
                other = yield solve(free ^ i, high | (1-b)*i, life-1, budget)
                if other is FAIL:
                    return FAIL
                return (Probe(i, False, other, first) if b else
                        Probe(i, True, first, other))
        return FAIL

    m = major.bit_count()
    FAIL = object()
    for k in range(min(m, horizon)+1):
        if (rank_cap is not None and k > rank_cap) or (m+2)**k > (1 << limit):
            return None
        root = run(solve(major, z, horizon, k))
        if root is FAIL:
            continue
        if type(root) is bool:
            root = Probe(area & -area, False, root, root)
            log['dummy'] += 1
        log['solved'] += 1
        log['rank'] = max(log['rank'], k)
        result = Plan(root, max(1, k), area, mode='restricted', terms=signed(pair))
        return result
    return None
