"""Three fixed probes for the equality/line gadget and addressed inner products."""

from dataclasses import dataclass

from depth_two import decode_guards
from restriction_compiler import _degree, field_product


def _missing_half_projections(rows, d, candidates):
    """Scan an iterable of rows once, tracking only the candidate half strings."""
    if d < 2 or d % 2 or candidates < 1:
        raise ValueError("use positive even width and positive candidate budget")
    half = d//2
    mask = (1 << half)-1
    limit = min(candidates, mask+1)
    seen_low, seen_high = bytearray(limit), bytearray(limit)
    for row in rows:
        if not 0 <= row < 1 << d:
            raise ValueError("row outside data cube")
        low, high = row & mask, row >> half
        if low < limit:
            seen_low[low] = 1
        if high < limit:
            seen_high[high] = 1
    low, high = seen_low.find(0), seen_high.find(0)
    if low < 0 or high < 0:
        return None
    return low | (high << half)


def find_anchor(gadget, *, candidates=256, max_rows=65536):
    """Find absent low and high projections without materializing the row table.

    None means that the candidate budget did not exhibit an anchor. Exceeding
    the permitted row-scan budget raises ValueError before any scan.
    """
    count = 1 << (2*gadget.M)
    if count > max_rows:
        raise ValueError("address table exceeds row-scan budget")
    return _missing_half_projections((gadget.row(a) for a in range(count)),
                                     gadget.d, candidates)


def three_probes(oracle, point, d, anchor):
    """XOR three evaluations with a common selector string and fixed half anchors."""
    half = d//2
    low = (1 << half)-1
    data = (1 << d)-1
    high = data ^ low
    selectors = point & ~data
    return (oracle(selectors | (point & low) | (anchor & high))
            ^ oracle(selectors | (anchor & low) | (point & high))
            ^ oracle(selectors | anchor))


@dataclass(frozen=True)
class AddressedIP:
    """k disjoint pairs on N data coordinates addressed by GF(N)^2.

    Data occupy the low N bits followed by b and a. Supply an irreducible
    polynomial of degree log2(N) for polynomial-basis field multiplication.
    """
    N: int
    k: int
    modulus: int

    def __post_init__(self):
        degree = _degree(self.N)
        if self.k < 1 or 2*self.k > self.N or self.modulus.bit_length() != degree+1:
            raise ValueError("invalid edge count or field modulus degree")

    @property
    def width(self):
        return self.N + 2*_degree(self.N)

    def edges(self, address):
        if not 0 <= address < self.N**2:
            raise ValueError("address outside cube")
        a, b = divmod(address, self.N)
        multiplier = a or 1
        def image(i):
            return field_product(multiplier, i, self.N, self.modulus) ^ b
        return tuple((image(2*i), image(2*i+1)) for i in range(self.k))

    def __call__(self, point):
        parity = 0
        for i,j in self.edges(point >> self.N):
            parity ^= (point >> i) & (point >> j) & 1
        return parity


def mux_oracle(payload, n, gadget):
    """Low n payload bits, then gadget bits, then top mux bit (one selects payload)."""
    mask = (1 << n)-1
    def oracle(point):
        high = point >> n
        if high >> gadget.width & 1:
            return payload(point & mask)
        return gadget(high)
    return oracle


def decode_mux(tree, n, gadget, gadget_assignment):
    """Pin the mux to its payload branch and restrict a tree to the low n bits."""
    if not 0 <= gadget_assignment < 1 << gadget.width:
        raise ValueError("gadget assignment outside cube")
    return decode_guards(tree, n, (1 << gadget.width) | gadget_assignment)


def learn_via_addressed_ip(payload, n, leaves, epsilon, gadget, learner, *, rng=None):
    """Decode four independently trained tree candidates and select by fresh labels."""
    from math import ceil, log
    import random
    from depth_two import _points

    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid learning parameters")
    rng = random.Random() if rng is None else rng
    target = mux_oracle(payload, n, gadget)
    size = leaves + gadget.N**2 * 4**gadget.k
    candidates = []
    for _ in range(4):
        tree = learner(target, n + gadget.width + 1, size, epsilon/32)
        candidates.append(decode_mux(tree, n, gadget, rng.getrandbits(gadget.width)))
    validation = ceil(log(128)/(2*(epsilon/8)**2))
    mistakes = [0]*len(candidates)
    for point in _points(n, (1 << n)-1, 0, validation, rng):
        label = payload(point)
        for i, tree in enumerate(candidates):
            mistakes[i] += tree(point) != label
    return candidates[min(range(4), key=mistakes.__getitem__)]


def synthesize_three_probes(oracle, n, selectors, q, anchor):
    """Recover an affine data branch for each selector setting using 3(d+1) MQs.

    The anchor is an ambient word supported on data coordinates. Correctness
    requires both chosen half projections to avoid all equality rows. A branch
    with more than q inferred coefficients is capped by a constant leaf.
    """
    from orbit_learner import Tree

    selectors = tuple(selectors)
    if (len(set(selectors)) != len(selectors) or any(i < 0 or i >= n for i in selectors)
            or q < 1):
        raise ValueError("invalid selector coordinates or line width")
    selector_set = set(selectors)
    data = [i for i in range(n) if i not in selector_set]
    half = len(data)//2
    left = sum(1 << i for i in data[:half])
    right = sum(1 << i for i in data[half:])
    if anchor & ~(left | right):
        raise ValueError("anchor must be supported on data")
    leaves = []
    for assignment in range(1 << len(selectors)):
        fixed = sum((assignment >> j & 1) << i for j,i in enumerate(selectors))
        def probe(point):
            return (oracle(fixed | (point & left) | (anchor & right))
                    ^ oracle(fixed | (point & right) | (anchor & left))
                    ^ oracle(fixed | anchor))
        bias = probe(0)
        live = [i for i in data if probe(1 << i) != bias]
        if len(live) > q:
            leaves.append(Tree(label=0))
            continue
        level = [Tree(label=bias ^ (word.bit_count() % 2)) for word in range(1 << len(live))]
        for bit in live:
            level = [Tree(bit=bit, zero=level[i], one=level[i+1])
                     for i in range(0, len(level), 2)]
        leaves.append(level[0])
    for bit in selectors:
        leaves = [Tree(bit=bit, zero=leaves[i], one=leaves[i+1])
                  for i in range(0, len(leaves), 2)]
    return leaves[0]


def learn_restriction_gadget(oracle, q, planes_bits=0, failure=1/16, *, rng=None, epsilon=None):
    """Compile the coordinate-permuted equality/line gadget; requires q >= 8.

    Uniform flip estimates fail with probability at most failure. Independent
    random half anchors add at most 2^(1+2M-floor(d/2)) failure probability.
    Output unfolds to at most 2^(2M+1+q) leaves, even off promise.
    """
    from math import ceil, log
    import random
    from depth_two import _points
    from orbit_learner import Tree

    k = _degree(q)
    if q < 8 or planes_bits < 0 or not 0 < failure < 1:
        raise ValueError("require q >= 8, nonnegative plane bits, and 0 < failure < 1")
    M = q + 2*k + planes_bits
    d = (1 << planes_bits) * q*q
    n = d + 2*M + 1
    if epsilon is not None:
        if not 0 < epsilon <= 1:
            raise ValueError("accuracy must lie in (0,1]")
        numer, denom = epsilon.as_integer_ratio()
        if numer << (d+1) < denom:
            return _truth_tree(oracle, n)
    rng = random.Random() if rng is None else rng
    budget = ceil(128*log(2*n/failure))
    selectors = []
    cube = (1 << n) - 1
    for bit in range(n):
        mask = 1 << bit
        flips = total = 0
        for x in _points(n, cube ^ mask, 0, budget, rng):
            flips += oracle(x) != oracle(x | mask)
            total += 1
        if 4*flips >= total:
            selectors.append(bit)
    if len(selectors) != 2*M+1:
        return Tree(label=0)
    anchor = rng.getrandbits(n) & (cube ^ sum(1 << i for i in selectors))
    return synthesize_three_probes(oracle, n, selectors, q, anchor)


def _truth_tree(oracle, n):
    """Construct an ordinary exact tree in time proportional to its truth table."""
    from orbit_learner import Tree
    level = [Tree(label=oracle(x)) for x in range(1 << n)]
    for bit in range(n):
        level = [Tree(bit=bit, zero=level[i], one=level[i+1])
                 for i in range(0, len(level), 2)]
    return level[0]


def reduction_gadget(n, leaves, epsilon):
    """Choose the parameters proving hardness of balanced-cut evaluation."""
    from math import ceil
    from fractions import Fraction
    from restriction_compiler import _modulus

    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid learning parameters")
    B = n + leaves + ceil(1/Fraction(epsilon)) + 64
    ell = (128*B - 1).bit_length()
    return AddressedIP(1 << ell, max(32, (B-1).bit_length()), _modulus(ell))
