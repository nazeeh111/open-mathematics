"""Exact membership-query learning for signed, injectively addressed data bits.

Coordinates are zero based. Inputs are packed as nonnegative integers and the
oracle returns a Boolean or 0/1. The result is an ordinary coordinate tree.
"""
from orbit_learner import Tree


def disagreement(left_tree, right_tree):
    """Find a common input on which two ordinary trees disagree, if any."""
    pending = [(left_tree, right_tree, 0, 0)]
    while pending:
        left, right, fixed, ones = pending.pop()
        if left.bit < 0 and right.bit < 0:
            if left.label != right.label:
                return ones
            continue
        split = left if left.bit >= 0 else right
        bit = 1 << split.bit
        for answer in (0, 1):
            if fixed & bit and answer != bool(ones & bit):
                continue
            next_left = left
            next_right = right
            if left.bit == split.bit:
                next_left = left.one if answer else left.zero
            if right.bit == split.bit:
                next_right = right.one if answer else right.zero
            pending.append((next_left, next_right, fixed | bit,
                            ones | bit if answer else ones))
    return None


def _fit_literals(n, coordinates, masks, query):
    """Infer one signed complement literal at every selector assignment."""
    assignments = [0]
    fixed = 0
    for i in coordinates:
        fixed |= 1 << i
        assignments.extend([x | (1 << i) for x in assignments])

    nodes = []
    for x in assignments:
        sign = query(x)
        code = 0
        for place, mask in enumerate(masks):
            if query(x | (mask & ~fixed)) != sign:
                code |= 1 << place
        if not 1 <= code <= n or fixed & (1 << (code - 1)):
            return None
        nodes.append(Tree(bit=code-1, zero=Tree(label=sign), one=Tree(label=1-sign)))

    # Assignment indices vary fastest in coordinates[0].
    for i in coordinates:
        nodes = [Tree(bit=i, zero=nodes[j], one=nodes[j+1])
                 for j in range(0, len(nodes), 2)]
    return nodes[0]


def learn_coded_address(n, leaves, oracle):
    """Learn the signed affine-address class with a supplied tree leaf bound.

    Different reachable addresses must select distinct memory coordinates
    disjoint from the address coordinates. Unused coordinates are allowed.
    The candidates require at most leaves**2 selector assignments each.
    """
    if n < 1 or leaves < 1:
        raise ValueError("positive dimension and leaf budget required")

    def query(x):
        value = oracle(x)
        if value not in (0, 1):
            raise ValueError("oracle must return Boolean labels")
        return int(value)

    masks = [sum(1 << i for i in range(n) if ((i+1) >> place) & 1)
             for place in range(n.bit_length())]
    anchor = query(0)
    singles = [query(1 << i) for i in range(n)]
    seen = set()
    winner = None
    for j, value in enumerate(singles):
        if value == anchor:
            continue
        coordinates = tuple(i for i in range(n) if i != j
                            and singles[i] == query((1 << i) | (1 << j)))
        if coordinates in seen or (1 << len(coordinates)) > leaves**2:
            continue
        seen.add(coordinates)
        candidate = _fit_literals(n, coordinates, masks, query)
        if candidate is None:
            continue
        if winner is None:
            winner = candidate
            continue
        x = disagreement(winner, candidate)
        if x is not None and winner(x) != query(x):
            winner = candidate
    if winner is None:
        raise ValueError("no viable candidate for the supplied model and budget")
    return winner
