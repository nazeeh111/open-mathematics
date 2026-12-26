"""Ordinary trees, integer prices and budgeted search over logical slots.

A slot and a raw coordinate are each named by a single one-bit mask.
The low bit of a block names its slot. A Plan stores a program for training.
Only a fully unfolded tree (trees.Node with integer leaves) is returned.
"""
from dataclasses import dataclass
from pathlib import Path
import sys

_here = Path(__file__).resolve().parent
sys.path.insert(0, str(_here.parent.parent / "gate-rank" / "code"))
sys.path.insert(0, str(_here))
from trees import Node, bits, demand
from sandwich import union


@dataclass(frozen=True, slots=True)
class Plan:
    area: int
    program: object
    chain: tuple
    fee: int
    floor: int

    @property
    def charge(self):
        return self.floor - 1


def join(a, b):
    return max(a, b) + int(a == b)


def memo(root, solve):
    """Run a finite, acyclic dynamic program without Python recursion.

    solve(key) is a generator. Each yield is a key needed before it can
    continue. Its return value is the entry to be stored.
    """
    table = {}
    pending = [(root, solve(root))]
    answer = None
    while pending:
        key, work = pending[-1]
        try:
            need = work.send(answer)
        except StopIteration as result:
            pending.pop()
            answer = table[key] = result.value
        else:
            if need in table:
                answer = table[need]
            else:
                pending.append((need, solve(need)))
                answer = None
    return answer, len(table)


def terminal(rows, low, high):
    """Opposite signs prescribe cones. None means both are still possible."""
    if not any(not p & low for p in rows[1]):
        return 0
    if not any(not q & high for q in rows[0]):
        return 1
    return None


def prices(parts, groups):
    own = {p.area & -p.area: p.charge for p in parts}
    classes = tuple(sorted(own)) if groups is None else groups
    return tuple((c, min(own[i] for i in bits(c))) for c in classes)


def separator(rows, parts, limit, stats, groups=None, pins=(0, 0)):
    """Find a fresh logical tree respecting the budget on every path."""
    slots = {p.area & -p.area: p for p in parts}
    demand(len(slots) == len(parts), "colliding slots")
    costs = prices(parts, groups)
    stats["separator_calls"] += 1

    def solve(state):
        low, high, reserve = state
        value = terminal(rows, low, high)
        if value is not None:
            return value
        for group, price in costs:
            available = group & ~(low | high)
            if not available:
                continue
            # Fix the first unqueried member, exploiting the observed symmetry.
            i = available & -available
            remain = reserve - price
            if remain < 0:
                stats["separator_cuts"] += 1
                continue
            zero = yield low | i, high, remain
            if zero is None:
                continue
            one = yield low, high | i, remain
            if one is not None:
                return Node(i, zero, one)
        return None

    root, count = memo((*pins, limit), solve)
    stats["separator_states"] += count
    return root


def realize(parts, point):
    return union(p.area for p in parts if (p.area & -p.area) & point)


def gap(root, rows, parts, stats, pins=(0, 0)):
    """Inspect one adverse corner per logical leaf. Return a raw gap word."""
    todo = [(root, *pins)]
    slots = sum(p.area & -p.area for p in parts)
    while todo:
        t, low, high = todo.pop()
        if isinstance(t, Node):
            todo.extend(((t.high, low, high | t.bit), (t.low, low | t.bit, high)))
            continue
        stats["corner_checks"] += 1
        favorable = high if t else low
        if not any(p & favorable == p for p in rows[t]):
            point = high if t else slots ^ low
            demand(not any(p & ~point == 0 for p in rows[1]) and
                   not any(q & point == 0 for q in rows[0]), "corner not a gap")
            return realize(parts, point)
    return None
