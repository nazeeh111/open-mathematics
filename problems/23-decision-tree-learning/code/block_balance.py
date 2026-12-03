"""One bounded-width hitting frequency and the dual-rail bent padding example."""

from fractions import Fraction
from math import ceil
import random

from coset_fourier import character, heavy_coset_coefficients
from depth_two import decode_guards
from fourier_value import exact_walsh
from orbit_learner import Tree


def hitting_frequency(oracle, n, edges, leaves, alpha, collision, failure=1/3,
                      *, rng=None, enumerate_small=True):
    """Extract one hitting mask from a Boolean 0/1 MQ oracle and explicit edges.

    The balance theorem supplies E[w^2] <= collision, total squared fiber defect
    <= (1-alpha)^2, and comparator error <= alpha^2/(256 collision)
    for a tree of the given leaf bound. No access to w is used. Off promise the result may be None.
    Every returned mask satisfies the width bound and hits every supplied edge.
    """
    alpha, collision = Fraction(alpha), Fraction(collision)
    if (n < 0 or leaves < 1 or not 0 < alpha <= 1 or collision < 1 or
            not 0 < failure < 1):
        raise ValueError("invalid extraction parameters")
    edges = tuple(edges)
    if any(not 0 <= e < 1 << n for e in edges):
        raise ValueError("edges must be ambient coordinate masks")
    width = (ceil(256*leaves*collision/alpha**2)-1).bit_length()
    tau = alpha**2 / (4*collision*leaves)

    def sign(point):
        bit = oracle(point)
        if bit not in (0, 1):
            raise ValueError("expected Boolean 0/1 labels")
        return 1 - 2*bit

    if enumerate_small and n <= 16 and (1 << n) <= 1/tau**4:
        spectrum = exact_walsh(sign(x) for x in range(1 << n))
        masks = (mask for mask, coeff in enumerate(spectrum) if abs(coeff) >= tau)
    else:
        masks = heavy_coset_coefficients(n, sign, 0, [1 << i for i in range(n)],
                                         tau, failure, rng)
    return next((mask for mask in masks if mask.bit_count() <= width and
                 all(mask & edge for edge in edges)), None)


def bent_pad(rails, r):
    """Bit-valued padding; layout is x on the low 2r bits and y on the high 2r."""
    if r < 1 or not 0 <= rails < 1 << (4*r):
        raise ValueError("invalid dual-rail input")
    mask = (1 << (2*r)) - 1
    y = rails >> (2*r)
    z = (rails & mask) ^ y
    return (y.bit_count() + (z & (z >> r) & ((1 << r)-1)).bit_count()) % 2


def transversal_edges(r):
    """Yield the 4^r complements of transversals, as masks of the 4r rail bits."""
    if r < 1:
        raise ValueError("r must be positive")
    full_half = (1 << (2*r))-1
    for x_bits in range(full_half+1):
        # The transversal uses x_bits on x and its complement on y.
        yield (full_half ^ x_bits) | (x_bits << (2*r))


def padded_oracle(payload, n, r):
    """XOR the low-n-bit payload with independent high dual rails."""
    if n < 0 or r < 1:
        raise ValueError("invalid dimensions")
    low = (1 << n)-1
    return lambda point: payload(point & low) ^ bent_pad(point >> n, r)


def decode_random_rails(tree, n, r, *, rng=None):
    """Uniformly pin the 4r rails and undo their common label flip in the tree."""
    if n < 0 or r < 1:
        raise ValueError("invalid dimensions")
    rng = random.Random() if rng is None else rng
    rails = rng.getrandbits(4*r)
    restricted = decode_guards(tree, n, rails)
    if not bent_pad(rails, r):
        return restricted
    nodes = [(restricted, False)]
    built = []
    while nodes:
        node, visited = nodes.pop()
        if node.bit < 0:
            built.append(Tree(label=node.label ^ 1))
        elif visited:
            one, zero = built.pop(), built.pop()
            built.append(Tree(bit=node.bit, zero=zero, one=one))
        else:
            nodes.extend(((node, True), (node.one, False), (node.zero, False)))
    return built.pop()

def reciprocal_balance_value(oracle, n, edges, leaves, penalty, error, failure=1/3,
                             *, rng=None, enumerate_small=True):
    """Estimate the reciprocal signed optimum from Boolean membership queries."""
    from math import log
    edges = tuple(edges)
    penalty, error = Fraction(penalty), Fraction(error)
    if n < 0 or leaves < 1 or penalty < 0 or not 0 < error < 1 or not 0 < failure < 1:
        raise ValueError("invalid value parameters")
    if any(not 0 <= edge < 1 << n for edge in edges):
        raise ValueError("edge outside cube")
    rng = random.Random() if rng is None else rng
    def sign(x):
        bit = oracle(x)
        if bit not in (0, 1):
            raise ValueError("expected Boolean labels")
        return 1 - 2*bit
    def weighted_term(mask, coeff):
        missed = sum(not (mask & edge) for edge in edges)
        return coeff**2 / (1 + penalty*missed)

    tau = error/(4*leaves)
    if enumerate_small and n <= 16 and (1 << n) <= 1/tau**4:
        spectrum = exact_walsh(sign(x) for x in range(1 << n))
        return sum(weighted_term(mask, v) for mask, v in enumerate(spectrum) if v)
    masks = heavy_coset_coefficients(n, sign, 0, [1 << i for i in range(n)],
                                     tau, failure/2, rng)
    if not masks:
        return Fraction(0)
    tolerance = error/(8*len(masks))
    count = ceil(2*log(4*len(masks)/failure)/tolerance**2)
    totals = [0] * len(masks)
    for _ in range(count):
        x = rng.getrandbits(n)
        value = sign(x)
        for i, mask in enumerate(masks):
            totals[i] += value*character(x & mask)
    estimate = sum(weighted_term(m, Fraction(v, count)) for m,v in zip(masks, totals))
    return min(Fraction(1), estimate)
