"""A deterministic field-based equality/line oracle and independent coordinate pins."""

from dataclasses import dataclass
import random


def _degree(q):
    if q < 2 or q & (q-1):
        raise ValueError("field size must be a power of two greater than one")
    return q.bit_length() - 1


def field_product(a, b, q, modulus):
    """Polynomial-basis GF(q) multiplication. The supplied modulus must be irreducible."""
    k = _degree(q)
    if modulus.bit_length() != k+1 or not 0 <= a < q or not 0 <= b < q:
        raise ValueError("wrong modulus degree or invalid field element")
    result = 0
    while b:
        if b & 1:
            result ^= a
        a <<= 1
        if a & q:
            a ^= modulus
        b >>= 1
    return result


@dataclass(frozen=True)
class RestrictionCompiler:
    """Supply irreducible binary moduli for GF(q) and GF(2^M).

    Low to high input fields are data, address y, address x, and a mode bit.
    Compute rows on demand, using O(d+M) bits for a d-bit row and field state.
    Exhaustively visiting all 2^(2M) rows is intended only for small tests.
    """
    q: int
    line_modulus: int
    row_modulus: int
    planes_bits: int = 0

    def __post_init__(self):
        if self.planes_bits < 0:
            raise ValueError("negative plane dimension")
        if self.line_modulus.bit_length() != _degree(self.q)+1:
            raise ValueError("incorrect line field modulus degree")
        if self.row_modulus.bit_length() != self.M+1:
            raise ValueError("incorrect row field modulus degree")

    @property
    def M(self):
        return self.q + 2*_degree(self.q) + self.planes_bits

    @property
    def d(self):
        return (1 << self.planes_bits) * self.q**2

    @property
    def width(self):
        return self.d + 2*self.M + 1

    def row(self, address):
        """Bit j of the equality row is the binary dot product of x and y^j."""
        field_size = 1 << self.M
        y = address & (field_size - 1)
        x = address >> self.M
        if not 0 <= x < field_size:
            raise ValueError("address outside cube")
        power = 1
        row = 0
        for j in range(self.d):
            row |= ((x & power).bit_count() % 2) << j
            power = field_product(power, y, field_size, self.row_modulus)
        return row

    def line(self, address):
        """Return the data mask of the selected affine graph in the selected plane."""
        k = _degree(self.q)
        slope = address & (self.q-1)
        intercept = (address >> k) & (self.q-1)
        plane = (address >> (2*k)) & ((1 << self.planes_bits)-1)
        result = 0
        for i in range(self.q):
            j = field_product(slope, i, self.q, self.line_modulus) ^ intercept
            result |= 1 << (plane*self.q**2 + i*self.q + j)
        return result

    def __call__(self, point):
        selectors = point >> self.d
        address = selectors & ((1 << (2*self.M))-1)
        mode = selectors >> (2*self.M)
        if mode not in (0, 1):
            raise ValueError("input outside cube")
        data = point & ((1 << self.d)-1)
        payload = (data & self.line(address)).bit_count() % 2 if mode else int(
            data == self.row(address))
        return selectors.bit_count() % 2 ^ payload


@dataclass(frozen=True)
class Pins:
    """Fixed bits are retained in ambient coordinates for transparent queries."""
    mask: int
    ones: int

    def apply(self, point):
        return (point & ~self.mask) | self.ones

    def restrict(self, oracle):
        return lambda point: oracle(self.apply(point))


def sample_pins(n, theta, *, rng=None):
    """Independently fix each coordinate with probability theta, to a fair bit."""
    if n < 0 or not 0 <= theta <= 1:
        raise ValueError("invalid pin parameters")
    rng = random.Random() if rng is None else rng
    # Rational Bernoulli trial avoids bias from rounding theta to a float.
    numerator, denominator = theta.as_integer_ratio()
    mask = ones = 0
    for i in range(n):
        if rng.randrange(denominator) < numerator:
            mask |= 1 << i
            ones |= rng.getrandbits(1) << i
    return Pins(mask, ones)


def _modulus(degree):
    """Find a monic irreducible over GF(2) by exhaustive monic trial division."""
    if degree == 1:
        return 3
    for candidate in range((1 << degree) + 1, 2 << degree, 2):
        for divisor in range(3, 1 << (degree//2 + 1), 2):
            remainder = candidate
            while remainder.bit_length() >= divisor.bit_length():
                remainder ^= divisor << (remainder.bit_length() - divisor.bit_length())
            if remainder == 0:
                break
        else:
            return candidate
    raise ArithmeticError("no irreducible found")


def learn_via_resistant_targets(oracle, n, leaves, epsilon, learner, *, rng=None):
    """Use four independent calls to learner(lifted_oracle, dimension, size, error)."""
    from fractions import Fraction
    from math import ceil, log
    from depth_two import _points, decode_guards

    if n < 0 or leaves < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid learning parameters")
    rng = random.Random() if rng is None else rng
    epsilon = Fraction(epsilon)
    g = (1 // epsilon).bit_length() - 1
    need = max(2, (ceil(2 + n + leaves + 1/epsilon) - 1).bit_length())
    q = 1 << (need - 1).bit_length()
    k = _degree(q)
    gadget = RestrictionCompiler(q, _modulus(k), _modulus(q + 2*k + g), g)
    payload_mask = (1 << n) - 1
    mode_bit = n + gadget.width + 1
    size = (1 << (2*gadget.M)) * (gadget.d + 1 + (1 << q)) + 2*leaves

    def lifted(point):
        if point >> mode_bit & 1:
            return oracle(point & payload_mask) ^ (point >> (mode_bit-1) & 1)
        return gadget((point >> n) & ((1 << gadget.width)-1))

    candidates = []
    for _ in range(4):
        tree = learner(lifted, mode_bit+1, size, epsilon/64)
        fixed = (1 << (mode_bit-n)) | rng.getrandbits(gadget.width)
        candidates.append(decode_guards(tree, n, fixed))
    counts = [0] * len(candidates)
    budget = ceil(log(128)/(2*(epsilon/8)**2))
    for point in _points(n, payload_mask, 0, budget, rng):
        label = oracle(point)
        for i, tree in enumerate(candidates):
            counts[i] += tree(point) != label
    return candidates[min(range(4), key=counts.__getitem__)]
