"""Unshared ordinary binary trees. All traversals use explicit stacks."""
from primes import bits, one, restrict, subsets, support


def predict(tree, word, path=None):
    while isinstance(tree, tuple):
        bit, low, high = tree
        if path is not None:
            path.append((bit, int(bool(word & bit))))
        tree = high if word & bit else low
    return tree


def verify(tree, n, target):
    """Check every leaf on both extreme completions. Requires monotonicity."""
    universe = (1 << n) - 1
    leaves = depth = covered = 0
    nodes = set()
    stack = [(tree, 0, 0)]
    while stack:
        node, fixed, high = stack.pop()
        if isinstance(node, int):
            assert node in (0, 1)
            assert target(high) == node == target(high | (universe ^ fixed))
            leaves += 1
            covered += 1 << (n - fixed.bit_count())
            depth = max(depth, fixed.bit_count())
            continue
        assert id(node) not in nodes
        nodes.add(id(node))
        bit, left, right = node
        assert 0 < bit <= universe and bit.bit_count() == 1 and not bit & fixed
        stack.extend(((left, fixed | bit, high), (right, fixed | bit, high | bit)))
    assert covered == 1 << n and len(nodes) + 1 == leaves
    return depth, leaves


def table(primes, bound):
    """Depth feasibility by restriction, then expand a fresh tree.

    A successful entry stores a *test*, or the leaf code -1 or -2.
    Zero means no tree in the available depth. Labels are not cached nodes.
    """
    full = support(primes)
    choice = {}
    stack = [(full, 0, 0)]
    while stack:
        free, high, cursor = stack.pop()
        key = (free, high)
        used = full.bit_count() - free.bit_count()
        if key in choice:
            continue
        if cursor == 0:
            if one(primes, high):
                choice[key] = -2
                continue
            if not one(primes, high | free):
                choice[key] = -1
                continue
            if used >= bound:
                choice[key] = 0
                continue
            cursor = free
        while cursor:
            bit = cursor & -cursor
            lo = (free ^ bit, high)
            hi = (free ^ bit, high | bit)
            need = lo if lo not in choice else hi
            if need not in choice:
                stack.append((free, high, cursor))
                stack.append((*need, 0))
                break
            if choice[lo] and choice[hi]:
                choice[key] = bit
                break
            cursor ^= bit
        else:
            choice[key] = 0

    if not choice[full, 0]:
        return None
    todo, finished = [(full, 0)], []
    while todo:
        free, high = todo.pop()
        if free < 0:
            right, left = finished.pop(), finished.pop()
            finished.append((high, left, right))
            continue
        step = choice[free, high]
        if step < 0:
            finished.append(-1 - step)
        else:
            todo.extend(((-1, step), (free ^ step, high | step), (free ^ step, high)))
    assert len(finished) == 1
    return finished[0]


def attach(mask, trees):
    """Place the trees indexed by the answer word below a fixed first stage."""
    for bit in reversed(list(bits(mask))):
        mask ^= bit
        trees = {x: (bit, trees[x], trees[x | bit]) for x in subsets(mask)}
    return trees[0]


def inspect(primes, guess, cutoff, bound):
    """A nonterminal section, a checked tree, or an infeasible depth."""
    parts = {}
    for high in subsets(guess):
        part = restrict(primes, guess, high)
        if support(part).bit_count() > cutoff:
            return part, None
        parts[high] = part
    children = {}
    for x, part in parts.items():
        child = table(part, bound)
        if child is None:
            return None, None
        children[x] = child
    return None, attach(guess, children)
