"""Search through the explicit tree. A final formula check gives one-sided error."""
from erasure import evaluate
from local_tests import violated
from witness import witness


def zero_paths(tree, dimension, cap, fixed=None):
    """Reachable zero leaves after restriction, with repeated tests suppressed.

    A frozen bit contributes no width. All other bits, including unused
    padding bits, are charged until after the width test.
    """
    fixed = {} if fixed is None else fixed
    todo = [(tree, 0, 0)]
    while todo:
        t, mask, word = todo.pop()
        if type(t) is int and t in (0, 1):
            if t == 0:
                yield mask, word
            continue
        if not isinstance(t, tuple) or len(t) != 3:
            raise ValueError("invalid explicit tree")
        i, left, right = t
        if type(i) is not int or not 0 <= i < dimension:
            raise ValueError("invalid query index")
        bit = 1 << i
        if i in fixed:
            todo.append((right if fixed[i] else left, mask, word))
        elif mask & bit:
            todo.append((right if word & bit else left, mask, word))
        elif mask.bit_count() < cap:
            todo.extend(((right, mask | bit, word | bit), (left, mask | bit, word)))


def extract(oracle, tree, dimension, cap, xor=True):
    """Return a cover when found. A failed charge never causes acceptance."""
    if dimension < oracle.dim + int(xor):
        raise ValueError("insufficient dimension")
    raw = (1 << oracle.dim) - 1
    for mask, word in zero_paths(tree, dimension, cap, {oracle.dim: 0} if xor else {}):
        charge = oracle.charge(raw & mask, raw & word)
        if not oracle.cover.missed(charge):
            return charge
    return None


def decode(instance, selection, center_cap, **kwargs):
    """Search only the image of the center-bit forms, then check the input."""
    record = witness(instance, selection, **kwargs)
    if len(record.centers) > center_cap:
        return None
    for y in range(1 << len(record.centers)):
        x = evaluate(record.forms, y)
        if not any(violated(c, x) for c in instance.clauses):
            return x
    return None
