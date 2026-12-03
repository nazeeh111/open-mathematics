"""Finite checks for the disjoint-clause slice of the Hitting Set encoding."""
from fractions import Fraction
from functools import lru_cache


def optimal_error(m, width, leaves):
    """Uniform minimum error for AND of m ORs of width w with a leaf budget.

    States list the untested bit counts of clauses not yet satisfied.
    An empty clause kills the conjunction; no remaining clauses means true.
    """
    if min(m, width, leaves) < 1:
        raise ValueError("positive parameters required")

    @lru_cache(None)
    def fit(state, budget):
        if not state or state[0] == 0:
            return Fraction(0)
        probability = Fraction(1)
        for bits in state:
            probability *= 1 - Fraction(1, 1 << bits)
        best = min(probability, 1 - probability)
        for bits in set(state):
            rest = list(state)
            rest.remove(bits)
            success = tuple(rest)
            failure = tuple(sorted(rest + [bits-1]))
            for left in range(1, budget):
                best = min(best, (fit(failure, left) + fit(success, budget-left))/2)
        return best

    return fit((width,)*m, leaves)


def backdoor_oracle(width, point):
    """Common vertex low, then 2^w private w-bit clauses, then the final auxiliary."""
    if width < 2 or point < 0:
        raise ValueError("invalid formula input")
    m = 1 << width
    blocks = point >> 1
    mask = m-1
    satisfied = True
    original_all_one = bool(point & 1)
    for _ in range(m):
        block = blocks & mask
        satisfied &= bool(block)
        original_all_one &= (block & (mask >> 1)) == (mask >> 1)
        blocks >>= width
    return int((bool(point & 1) or satisfied) and (not original_all_one or blocks & 1))


def gadget_oracle(payload, n, address_bits, degree):
    """Mux an arbitrary payload and an addressed conjunction of degree r+1."""
    if min(n, address_bits, degree) < 0:
        raise ValueError("invalid gadget parameter")
    width = degree+1
    groups = 1 << address_bits
    mask = (1 << width)-1
    gadget_bits = address_bits + groups*width
    def evaluate(point):
        high = point >> n
        if high >> gadget_bits & 1:
            return payload(point & ((1 << n)-1))
        address = high & (groups-1)
        return int((high >> (address_bits + address*width)) & mask == mask)
    return evaluate


def lookup_mux(payload, n, q):
    """Original bits low, then group address, N q-bit groups, N-bit table, mode."""
    if n < 0 or q < 1:
        raise ValueError("invalid lookup dimensions")
    N = 1 << q
    payload_mask = (1 << n)-1
    table_pos = n + q + N*q
    mode_pos = table_pos + N
    def oracle(point):
        if point >> mode_pos & 1:
            return payload(point & payload_mask)
        address = (point >> n) & (N-1)
        key = (point >> (n + q + q*address)) & (N-1)
        return (point >> (table_pos + key)) & 1
    return oracle


def learn_via_lookup(payload, n, leaves, epsilon, learner, *, rng=None):
    """Given a promised learner for the far targets, return a tree on the payload."""
    from depth_two import _points
    from orbit_learner import Tree
    from fractions import Fraction
    from math import ceil, log
    import random
    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid learning parameters")
    rng = random.Random() if rng is None else rng
    epsilon = Fraction(epsilon)
    scale = n + leaves + ceil(1/epsilon) + 64
    q = 16 * (scale-1).bit_length()
    N = 1 << q
    aux = q + N*q + N
    oracle = lookup_mux(payload, n, q)
    candidates = []
    for _ in range(4):
        tree = learner(oracle, n+aux+1, leaves+2*N*N, epsilon/32)
        # Sample the uniform nuisance assignment lazily on queried variables.
        fixed = {n+aux: 1}
        work, built = [(tree, False)], []
        while work:
            node, visited = work.pop()
            if node.bit < 0:
                built.append(node)
            elif node.bit >= n:
                if node.bit not in fixed:
                    fixed[node.bit] = rng.getrandbits(1)
                work.append((node.one if fixed[node.bit] else node.zero, False))
            elif visited:
                one, zero = built.pop(), built.pop()
                built.append(Tree(bit=node.bit, zero=zero, one=one))
            else:
                work.extend(((node, True), (node.one, False), (node.zero, False)))
        candidates.append(built.pop())
    errors = [0]*len(candidates)
    for point in _points(n, (1<<n)-1, 0, ceil(log(128)/(2*(epsilon/8)**2)), rng):
        label = payload(point)
        for i, tree in enumerate(candidates):
            errors[i] += tree(point) != label
    return candidates[min(range(4), key=errors.__getitem__)]
