"""Small executable model of the sampled-column algorithm.

Assumes normalized, unequal coprime tile sides a < b and integral board.
No knowledge of a packing is used in column generation.  The encodings
are enumerated combinatorially, with budget bounds checked during decoding.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import gcd


def need(test, *info):
    if not test:
        raise ArithmeticError(info)


def words(H, a, b, d):
    """All bottom-to-top orientation words, with V for one vacant cell."""
    stack = [(H, d, "")]
    while stack:
        space, rem, word = stack.pop()
        if space == 0:
            yield word
            continue
        if space >= a:
            stack.append((space - a, rem, word + "A"))
        if space >= b:
            stack.append((space - b, rem, word + "B"))
        if rem:
            stack.append((space - 1, rem - 1, word + "V"))


def noncrossing(n):
    """All partitions obtainable from the two first/last flags per leaf."""
    pending = [(0, (), ())]
    while pending:
        j, groups, stack = pending.pop()
        if len(stack) > n - j:
            continue
        if j == n:
            yield groups
            continue
        for fresh in (False, True):
            if fresh:
                k = len(groups)
                gs = groups + ((j,),)
                up = stack + (k,)
            elif stack:
                k = stack[-1]
                gs = groups[:k] + (groups[k] + (j,),) + groups[k + 1 :]
                up = stack
            else:
                continue
            pending.append((j + 1, gs, up))
            pending.append((j + 1, gs, up[:-1]))


@lru_cache(None)
def phase_options(mod, xmod, leaves, K, q):
    """Enumerate all legal partition, anchor and difference codes.

    A star is a vacancy leaf. A dot is a retained projected letter.
    Dropping the closing difference of each component is harmless.
    """
    options = set()
    for partition in noncrossing(len(leaves)):
        free = 0
        schedule = []
        for group in partition:
            anchors = [i for i, z in enumerate(group) if leaves[z] == "*"]
            if anchors:
                t = anchors[0]
                group = group[t:] + group[:t]
            else:
                free += 1
            schedule.append((None, group[0]))
            schedule.extend(zip(group, group[1:]))
        if free > q + 1:
            continue
        pending = [((), 2 * K)]
        while pending:
            values, budget = pending.pop()
            j = len(values)
            if j == len(schedule):
                ordered = [0] * len(leaves)
                for (_, index), phase in zip(schedule, values):
                    ordered[index] = phase
                options.add(tuple(ordered))
                continue
            prev, cur = schedule[j]
            if prev is None:
                origins = (xmod,) if leaves[cur] == "*" else range(mod)
                for value in origins:
                    pending.append((values + (value,), budget))
                continue
            # This component's leaves are consecutive in the encoding.
            lo = -min(budget, (mod - 1) // 2)
            hi = min(budget, mod // 2)
            for diff in range(lo, hi + 1):
                value = (values[-1] + diff) % mod
                if leaves[cur] == "*" and value != xmod:
                    continue
                pending.append((values + (value,), budget - abs(diff)))
    return tuple(sorted(options))


def run_starts(n, bound):
    """Subsets of A ranks containing rank 0, enumerated by increasing rank."""
    if not n:
        yield ()
        return
    stack = [(0,)]
    while stack:
        ranks = stack.pop()
        yield ranks
        if len(ranks) < bound:
            stack.extend(ranks + (i,) for i in range(ranks[-1] + 1, n))


def projected(word, x, a, b, K, q, kind, limit):
    """Read only the occurrences of kind, retaining all vacancies as anchors."""
    mod = b if kind == "A" else a
    size = word.count(kind)
    starts = run_starts(size, limit) if kind == "A" else [tuple(range(size))]
    answer = set()
    for ranks in starts:
        rank_set = set(ranks)
        rank = 0
        leaves = ""
        for sym in word:
            if sym == "V":
                leaves += "*"
            elif sym == kind:
                if rank in rank_set:
                    leaves += "."
                rank += 1
        for vals in phase_options(mod, x % mod, leaves, K, q):
            symbols = [v for v, k in zip(vals, leaves) if k == "."]
            lens = [j - i for i, j in zip(ranks, ranks[1:] + (size,))]
            answer.add(tuple(v for v, run in zip(symbols, lens) for _ in range(run)))
    return answer


def stamps(W, H, a, b, K, x):
    """Enumerate real sample-column candidates as sets of full rectangles."""
    d = min(K // a, H)
    q = H // (a * b)
    cap = 2 * (1 + d + 2 * K // a + 2 * H // b) - 1
    states = set()
    for word in words(H, a, b, d):
        options = [projected(word, x, a, b, K, q, kind, cap) for kind in "AB"]
        for u, v in product(*options):
            heights = {"A": (b, a, iter(u)), "B": (a, b, iter(v))}
            y = 0
            tiles = []
            for kind in word:
                if kind == "V":
                    y += 1
                    continue
                w, h, phases = heights[kind]
                left = x - (x - next(phases)) % w
                if left < 0 or left + w > W:
                    break
                tiles.append((left, y, w, h))
                y += h
            else:
                need(y == H, word, H)
                states.add(frozenset(tiles))
    return states


def incident(tiles, x):
    return frozenset(r for r in tiles if r[0] <= x < r[0] + r[2])


def step_cost(W, H, i, left, j, right):
    """Validate the physical union and count exactly the new uncovered cells."""
    both = left | right
    if incident(both, i) != left or incident(both, j) != right:
        return None
    boxes = []
    vacancy = (min(j, W - 1) - i) * H
    for x, y, w, h in both:
        if any(u < x + w and x < U and v < y + h and y < V for u, v, U, V in boxes):
            return None
        boxes.append((x, y, x + w, y + h))
        vacancy -= h * max(0, min(x + w, j + 1, W) - max(x, i + 1))
    need(vacancy >= 0, both, i, j)
    return vacancy


def solve(W, H, a, b, n, stats=None):
    """Layered search. Each retained key remembers one predecessor."""
    need(
        all(type(v) is int for v in (W, H, a, b, n))
        and 1 <= a < b
        and gcd(a, b) == 1
        and W > 0
        and H > 0
        and n >= 0
    )
    if stats is None:
        stats = Counter()
    K = W * H - n * a * b
    if K < 0:
        return None
    empty = frozenset()
    layers = {-1: {(empty, 0): None}}
    for j in range(W + 1):
        options = (empty,) if j == W else stamps(W, H, a, b, K, j)
        frontier = {}
        stats["candidate columns"] += len(options)
        for i in range(max(-1, j - a), j):
            for left, spent in layers[i]:
                for right in options:
                    stats["arcs tested"] += 1
                    extra = step_cost(W, H, i, left, j, right)
                    if extra is not None and spent + extra <= K:
                        key = right, spent + extra
                        frontier.setdefault(key, (i, left, spent))
        stats["states visited"] += len(frontier)
        layers[j] = frontier
    if (empty, K) not in layers[W]:
        return None
    selected = []
    all_tiles = set()
    node = (W, empty, K)
    while node is not None:
        i, tiles, cost = node
        selected.append(i)
        all_tiles.update(tiles)
        node = layers[i][tiles, cost]
    selected.reverse()
    need(len(all_tiles) == n, selected, all_tiles)
    return selected, frozenset(all_tiles)


def decide(A, B, a, b, n):
    """Exact decision on positive five-integer inputs. Intended for small kernels."""
    from waste_kernel import reduce_pallet

    plan = reduce_pallet(A, B, a, b, n)
    if plan.answer is not None:
        return plan.answer
    w, h, u, v, k = plan.core
    return solve(max(w, h), min(w, h), u, v, k) is not None
