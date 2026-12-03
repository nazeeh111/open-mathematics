"""Cover known hyperedges by a union of low-width Fourier frequencies."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import ceil
import random

from coset_fourier import heavy_coset_coefficients
from fourier_value import exact_walsh
from orbit_learner import Tree


def greedy_cover(frequencies, edges):
    """Return (union, selected masks) or None if no remaining mask makes progress."""
    frequencies = sorted(set(frequencies))
    remaining = set(edges)
    selected = []
    union = 0
    while remaining:
        if not frequencies:
            return None
        best = min(frequencies, key=lambda f: sum(not (f & e) for e in remaining))
        missed = {e for e in remaining if not (e & best)}
        if len(missed) == len(remaining):
            return None
        selected.append(best)
        union |= best
        remaining = missed
    return union, tuple(selected)


def multihit(oracle, n, edges, leaves, gamma, failure=1/3, *,
             rng=None, enumerate_small=True):
    """Use a 0/1 oracle and an s-leaf comparator correlation promise gamma.

    With high probability all frequencies at cutoff gamma/(4s) enter the
    list before the width filter. If b bounds each edge's total squared
    missed Fourier mass, each step leaves at most (4b/gamma^2) times as many
    edges under the promise. The input needs no b, comparator, or weights.
    """
    gamma = Fraction(gamma)
    if n < 0 or leaves < 1 or not 0 < gamma <= 1 or not 0 < failure < 1:
        raise ValueError("invalid extraction parameters")
    edges = tuple(edges)
    if any(not 0 <= e < 1 << n for e in edges):
        raise ValueError("edge outside ambient cube")
    if not edges:
        return 0, ()
    cutoff = gamma / (4*leaves)
    width = (ceil(64*leaves/gamma**2)-1).bit_length()

    def sign(point):
        bit = oracle(point)
        if bit not in (0, 1):
            raise ValueError("expected Boolean 0/1 labels")
        return 1 - 2*bit

    if enumerate_small and n <= 16 and (1 << n) <= 1/cutoff**4:
        coefficients = exact_walsh(sign(x) for x in range(1 << n))
        masks = (f for f, c in enumerate(coefficients) if abs(c) >= cutoff)
    else:
        masks = heavy_coset_coefficients(n, sign, 0, [1 << i for i in range(n)],
                                         cutoff, failure, rng)
    return greedy_cover((f for f in masks if f.bit_count() <= width), edges)


def address_oracle(N):
    """Read low data bit y_a, where the high log2(N) bits encode a."""
    if N < 1 or N & (N-1):
        raise ValueError("N must be a power of two")
    def oracle(point):
        address = point >> N
        if not 0 <= address < N:
            raise ValueError("input outside cube")
        return point >> address & 1
    return oracle


def address_edges(N, t):
    """Yield complements of size-t subsets within the N low data coordinates."""
    if N < 1 or N & (N-1) or not 0 <= t < N:
        raise ValueError("require power-of-two N and 0 <= t < N")
    all_data = (1 << N)-1
    for omitted in combinations(range(N), t):
        yield all_data ^ sum(1 << i for i in omitted)


@dataclass(frozen=True)
class NAEPlan:
    W: int
    k: int
    n0: int
    D: int
    C0: int
    C1: int
    Q: int
    L: int
    t: int
    B: int | None = None


def nae_plan_from_width(W, *, B=None):
    """Plan from W=floor(log2 B), without constructing B or any hyperedge."""
    if W < 1:
        raise ValueError("width budget must be positive")
    max_degree = (W.bit_length()-1)//4
    k = max(0, max_degree.bit_length()-1)
    n0, degree = 3**k, 2**k
    c0, c1 = 1, 1
    for _ in range(k):
        c0, c1 = 3*min(c0, c1), c0+c1
    omitted = min(c0, c1)-1
    return NAEPlan(W, k, n0, degree, c0, c1, omitted, W//n0, omitted//degree, B)


def prepare_nae(n, leaves, epsilon):
    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid learning parameters")
    B = n + leaves + ceil(1/Fraction(epsilon)) + 64
    return nae_plan_from_width(B.bit_length()-1, B=B)


def nae_block(k, data):
    """Evaluate the read-once ternary NAE composition of depth k."""
    if k < 0 or data < 0 or data.bit_length() > 3**k:
        raise ValueError("invalid NAE input")
    count = 3**k
    while count > 1 and data:
        count //= 3
        next_level = 0
        for i in range((data.bit_length()+2)//3):
            triple = (data >> (3*i)) & 7
            next_level |= int(triple not in (0, 7)) << i
        data = next_level
    return data


def nae_product(k, copies, rails):
    if k < 0 or copies < 1 or rails < 0 or rails.bit_length() > copies*3**k:
        raise ValueError("invalid product input")
    n0 = 3**k
    mask = (1 << n0)-1
    result = 0
    while rails:
        result ^= nae_block(k, rails & mask)
        rails >>= n0
    return result


def product_edges(n0, omitted, copies):
    """Lazily yield a union of complements, omitting Q bits in every block.

    Advance same-weight binary masks in each block as an odometer. No list
    of binomial(n0,Q) subsets or its Cartesian power is materialized.
    """
    if n0 < 1 or not 0 <= omitted < n0 or copies < 1:
        raise ValueError("invalid block edge dimensions")
    block = (1 << n0)-1
    full = (1 << (n0*copies))-1
    first = (1 << omitted)-1
    last = first << (n0-omitted)
    missing = first * (full//block)
    while True:
        yield full ^ missing
        if first == last:
            return
        for shift in range(0, n0*copies, n0):
            word = (missing >> shift) & block
            if word == last:
                missing ^= (word ^ first) << shift
                continue
            # Next binary integer of the same Hamming weight.
            low_bit = word & -word
            raised = word + low_bit
            successor = raised | (((raised ^ word)//low_bit) >> 2)
            missing ^= (word ^ successor) << shift
            break
        else:
            return


def nae_padded_oracle(payload, n, k, copies):
    if n < 0 or k < 0 or copies < 1:
        raise ValueError("invalid padded dimensions")
    data = (1 << n)-1
    return lambda point: payload(point & data) ^ nae_product(k, copies, point >> n)


def decode_nae_rails(tree, n, k, copies, *, rng=None):
    """Uniformly fix all padding rails, undo their sign, and return a payload tree."""
    if n < 0 or k < 0 or copies < 1:
        raise ValueError("invalid padded dimensions")
    rng = random.Random() if rng is None else rng
    rails = rng.getrandbits(copies * 3**k)
    flip = nae_product(k, copies, rails)
    nodes = [(tree, False)]
    built = []
    while nodes:
        node, visited = nodes.pop()
        if node.bit < 0:
            built.append(Tree(label=node.label ^ flip))
        elif node.bit >= n:
            nodes.append((node.one if rails >> (node.bit-n) & 1 else node.zero, False))
        elif visited:
            one, zero = built.pop(), built.pop()
            built.append(Tree(bit=node.bit, zero=zero, one=one))
        else:
            nodes.extend(((node, True), (node.one, False), (node.zero, False)))
    return built.pop()
