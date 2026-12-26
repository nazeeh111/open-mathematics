"""Ordinary Boolean trees and read-once AND/OR formulas. Bits are singleton masks."""
from dataclasses import dataclass
from fractions import Fraction


def bits(x):
    while x:
        i = x & -x
        yield i
        x ^= i


def demand(condition, why):
    if not condition:
        raise ValueError(why)


@dataclass(slots=True)
class Node:
    bit: int
    low: object
    high: object


def unfold(initial, step):
    """step returns a bit label or (singleton mask, state after 0, state after 1).
    Always allocate both child occurrences separately. No recursion-limit assumptions.
    """
    todo = [initial]
    done = []
    while todo:
        state = todo.pop()
        if isinstance(state, Node):
            state.high = done.pop()
            state.low = done.pop()
            done.append(state)
            continue
        move = step(state)
        if isinstance(move, int):
            demand(move in (0, 1), "non-Boolean label")
            done.append(move)
        else:
            i, left, right = move
            todo.extend((Node(i, None, None), right, left))
    demand(len(done) == 1, "bad expansion stack")
    return done[0]


def predict(tree, x):
    while isinstance(tree, Node):
        tree = tree.high if x & tree.bit else tree.low
    return tree


def leaves(tree):
    """Yield consistent (tested, ones, label) triples, rejecting accidental DAGs."""
    stack = [(tree, 0, 0)]
    seen = set()
    while stack:
        t, tested, ones = stack.pop()
        if isinstance(t, Node):
            i = t.bit
            demand(id(t) not in seen, "sharing or cycle in returned tree")
            seen.add(id(t))
            demand(i > 0 and not i & (i - 1) and not i & tested, "repeated or invalid bit")
            stack.append((t.high, tested | i, ones | i))
            stack.append((t.low, tested | i, ones))
        else:
            demand(t in (0, 1), "bad leaf")
            yield tested, ones, t


def summary(tree):
    count = depth = 0
    mass = Fraction()
    for tested, _, _ in leaves(tree):
        d = tested.bit_count()
        depth = max(d, depth)
        count += 1
        mass += Fraction(1, 1 << d)
    demand(mass == 1, "leaf volumes do not sum to one")
    return count, depth


def ceil_log(x):
    """Ceiling of log2(x), for rational x >= 1."""
    q = Fraction(x)
    demand(q >= 1, "logarithm below zero")
    return ((q.numerator - 1) // q.denominator).bit_length()


def cap(n, size, epsilon):
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, "invalid problem parameters")
    return min(n, 3 * (8 * ceil_log(size) + ceil_log(1 / Fraction(epsilon))))


@dataclass(frozen=True, slots=True)
class Gate:
    stop: int  # AND stops on 0, OR stops on 1
    children: tuple  # each is a Gate or a positive singleton mask


def components(U, adj, complement):
    out = []
    left = U
    while left:
        todo = left & -left
        comp = 0
        while todo:
            i = todo & -todo
            left &= ~i
            comp |= i
            neigh = ~adj[i] if complement else adj[i]
            todo = (todo | neigh) & left
        out.append(comp)
    return out


def induce(U, adj):
    """Cotree of a nonempty AND graph. Return None when decomposition fails."""
    demand(U > 0, "empty support")
    tasks = [U]
    done = []
    while tasks:
        p = tasks.pop()
        if isinstance(p, tuple):
            stop, arity = p
            children = done[-arity:]
            del done[-arity:]
            children.sort(key=lambda y: isinstance(y, Gate))
            done.append(Gate(stop, tuple(children)))
        elif p.bit_count() == 1:
            done.append(p)
        else:
            for complement in (False, True):
                cc = components(p, adj, complement)
                if len(cc) > 1:
                    tasks.append((int(not complement), len(cc)))
                    tasks.extend(reversed(cc))
                    break
            else:
                return None
    return done[0]


def schedule(root):
    """Return the literal order and forward jumps. -1 and -2 mean outputs 0 and 1."""
    order = []
    finish = {}
    begin = {}
    todo = [(root, False)]
    while todo:
        g, back = todo.pop()
        if back:
            finish[id(g)] = len(order)
            continue
        begin[id(g)] = len(order)
        if isinstance(g, int):
            order.append(g)
        else:
            todo.append((g, True))
            todo.extend((h, False) for h in reversed(g.children))
    jumps = [None] * len(order)
    stack = [(root, -1, -2)]
    while stack:
        g, low, high = stack.pop()
        if isinstance(g, int):
            jumps[begin[id(g)]] = (low, high)
        else:
            end = finish[id(g)]
            for h in g.children:
                i = finish[id(h)] if isinstance(h, Gate) else begin[id(h)] + 1
                next0 = i if g.stop == 1 and i < end else low
                next1 = i if g.stop == 0 and i < end else high
                stack.append((h, next0, next1))
    return tuple(order), tuple(jumps)


def evaluate(plan, x):
    order, jumps = plan
    pos = 0
    while pos >= 0:
        pos = jumps[pos][bool(x & order[pos])]
    return -pos - 1


def compile_step(state):
    plan, pos, remaining = state
    if pos < 0:
        return -pos - 1
    if remaining == 0:
        return 0
    order, jumps = plan
    a, b = jumps[pos]
    return order[pos], (plan, a, remaining - 1), (plan, b, remaining - 1)


def compile_formula(root, depth):
    return unfold((schedule(root), 0, depth), compile_step)
