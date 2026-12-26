"""Find interleaved programs and numerical lower bounds on child rank."""
from budget import Node, Plan, bits, demand, join, memo, terminal

# Internal stop used only at the local action horizon. The final expansion
# will already have used all allowed raw probes if it ever sees this.
ABORT = -1


def list_order(rows, area):
    """Recognize a chain and choose its raw prefix order from the true lists."""
    order = []
    while area:
        stop = next(((i, b) for b in (0, 1) for i in rows[b]
                     if i.bit_count() == 1), None)
        if stop is None:
            return ()
        i, b = stop
        order.append(stop)
        area ^= i
        if area:
            # On the continuing side every opposite prime loses i.
            # Other primes of the same sign are unchanged.
            demand(all(p & i for p in rows[1-b]), "canalizing witness")
            rows = tuple(tuple(p ^ i for p in side) if j != b else
                         tuple(p for p in side if p != i) for j, side in enumerate(rows))
    return tuple(order)


def as_list(area, order):
    leaf = 1 - order[-1][1]
    for i, sign in reversed(order):
        leaf = Node(i, leaf, 1) if sign else Node(i, 0, leaf)
    return Plan(area, leaf, order, 1, 1)


def price(rows, parts, fee, complete):
    """All entries used here are computed from total, already known children."""
    shortest = min(p.bit_count() for side in rows for p in side)
    val = max(2, shortest, 1 + (fee+9)//7, *(p.floor for p in parts))
    if complete:
        # For AND (resp. OR) the one (resp. zero) prime of a pure child
        # is unique. A literal is pure in both orientations. In a list
        # the last bit can be given either sign.
        mixed = sum(bool(p.chain) and any(b != complete-1 for _, b in p.chain[:-1])
                    for p in parts)
        val = max(val, sum(p.charge for p in parts) + max(1, mixed))
    return val


def optimize(rows, parts, limit, horizon, stats):
    """Optimize the rank certificate at an exact gate.

    Each heavy request uses child.charge of the path budget but its full
    child.fee for the rank certificate. A light probe uses no path budget.
    Zero and one are independent continuations. A heavy child is invoked
    only once on a path and a light chain has at most one live suffix.
    """
    stats["planning_calls"] += 1
    slots = {p.area & -p.area: p for p in parts}
    keys = tuple(sorted(slots))
    demand(len(keys) == len(parts), "program domain")
    place = {i: k for k, i in enumerate(keys)}

    def solve(state):
        low, high, progress, left, reserve = state
        value = terminal(rows, low, high)
        if value is not None:
            return 0, value
        if not left:
            stats["cap_stops"] += 1
            return 0, ABORT
        best = None
        for i in keys:
            if i & (low | high):
                continue
            child = slots[i]
            remain = reserve - child.charge
            if remain < 0:
                stats["plan_cuts"] += 1
                continue
            if child.chain:
                index = place[i]
                t = progress[index]
                test, stop = child.chain[t]
                final = t + 1 == len(child.chain)
                hit = int(stop)
            else:
                test, final, hit = child.program, True, 0
            succ = []
            for b in (0, 1):
                l, h, q = low, high, progress
                if final or b == hit:
                    if b:
                        h |= i
                    else:
                        l |= i
                else:
                    # All earlier raw answers were misses, so no extra
                    # path information is needed to represent the suffix.
                    q = progress[:index] + (t+1,) + progress[index+1:]
                ans = yield l, h, q, left-1, remain
                if ans is None:
                    break
                succ.append(ans)
            if len(succ) < 2:
                continue
            (a, x), (b, y) = succ
            bound = join(a, b) if child.chain else child.fee + max(a, b)
            if best is None or bound < best[0]:
                best = bound, Node(test, x, y)
                if bound <= 1:
                    break
        return best

    choice, count = memo((0, 0, (0,)*len(keys), horizon, limit), solve)
    stats["plan_states"] += count
    return choice


def gate(area, rows, logical, parts, complete, limit, horizon, stats):
    order = list_order(rows, area)
    if order:
        stats["lists"] += 1
        return as_list(area, order)
    if not complete:
        choice = optimize(logical, parts, limit, horizon, stats)
        demand(choice is not None, "no legal program")
        fee, program = choice
    else:
        # In logical coordinates a complete node is AND or OR. Do not
        # allocate one exponential table over its complete set of slots.
        stop = int(len(logical[1]) != 1)
        complete = 1 + stop
        acc = parts[0]
        pure = lambda p: p.chain and all(b == stop for _, b in p.chain[:-1])
        for p in parts[1:]:
            mask = acc.area | p.area
            if pure(acc) and pure(p):
                acc = as_list(mask, tuple((i, stop) for i in bits(mask)))
                continue
            i, j = acc.area & -acc.area, p.area & -p.area
            toy = ((i, j), (i | j,))
            pair = toy[::-1] if stop else toy
            choice = optimize(pair, (acc, p), acc.charge + p.charge, horizon, stats)
            demand(choice is not None, "no legal binary program")
            cost, node = choice
            # A mixed list in one child and a pure sibling may still
            # give a list. Restore it for use in the next bracket.
            if acc.chain and p.chain and (pure(acc) or pure(p)):
                head, tail = (acc, p) if pure(acc) else (p, acc)
                merged = tuple((q, stop) for q in bits(head.area)) + tail.chain
                acc = as_list(mask, merged)
            else:
                acc = Plan(mask, node, (), cost, max(acc.floor, p.floor, 2))
        fee, program = acc.fee, acc.program
    floor = price(rows, parts, fee, complete)
    return Plan(area, program, (), fee, floor)
