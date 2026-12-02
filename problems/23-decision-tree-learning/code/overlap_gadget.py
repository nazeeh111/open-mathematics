"""Deterministic finite constructions for the overlapping-witness reduction.

Vertex IDs are consecutive integers starting at zero. The part of each vertex
is supplied in the same order. A cover constraint is (Toeplitz seed, mask).
Mask bits describe colored edge types. A graph edge covers a constraint when
its projected type is absent. Enumerating the full universe costs F(k,h).
"""
from itertools import combinations, product


def toeplitz(value, input_bits, output_bits, seed):
    """Multiply by a binary Toeplitz matrix specified by its diagonals."""
    if input_bits < 1 or output_bits < 1:
        raise ValueError("matrix dimensions must be positive")
    if not 0 <= value < 1 << input_bits:
        raise ValueError("input outside matrix domain")
    if not 0 <= seed < 1 << (input_bits + output_bits - 1):
        raise ValueError("seed outside diagonal table")
    result = 0
    for index in range(output_bits):
        # Entry (i,j) reads diagonal seed bit output_bits - 1 - i + j.
        window = seed >> (output_bits - 1 - index)
        result |= ((window & value).bit_count() % 2) << index
    return result


def assignment_masks(part_count, palette):
    """Yield one type mask for each assignment of hash values to parts."""
    for labels in product(range(palette), repeat=part_count):
        mask = 0
        for block, (left, right) in enumerate(combinations(range(part_count), 2)):
            index = (block * palette + labels[left]) * palette + labels[right]
            mask |= 1 << index
        yield mask


def clique_free_masks(part_count, palette):
    """Enumerate all clique-free masks once, including the empty mask."""
    if part_count < 2 or palette < 1:
        raise ValueError("at least two parts and one palette entry required")
    type_count = part_count * (part_count - 1) // 2 * palette**2
    # A new clique's largest type is the bit just inserted.
    ending_at = [[] for _ in range(type_count)]
    for clique in assignment_masks(part_count, palette):
        ending_at[clique.bit_length() - 1].append(clique)
    pending = [0]
    while pending:
        mask = pending.pop()
        yield mask
        for index in range(mask.bit_length(), type_count):
            extended = mask | (1 << index)
            if all(extended & clique != clique for clique in ending_at[index]):
                pending.append(extended)


class CliqueCover:
    """Set system with one row per supplied edge of a multipartite graph."""

    def __init__(self, parts, edges, h):
        self.parts = tuple(parts)
        if not self.parts or h < 1:
            raise ValueError("nonempty graph and positive row limit required")
        self.part_count = len(set(self.parts))
        if self.part_count < 2 or set(self.parts) != set(range(self.part_count)):
            raise ValueError("give consecutive nonempty parts starting at zero")
        self.input_bits = max(1, (len(self.parts) - 1).bit_length())
        self.output_bits = (16 * h**2 - 1).bit_length()
        self.palette = 1 << self.output_bits
        self.seed_count = 1 << (self.input_bits + self.output_bits - 1)
        blocks = {pair: i for i, pair in enumerate(combinations(range(self.part_count), 2))}
        self.rows = []
        for u, v in edges:
            if not (0 <= u < len(self.parts) and 0 <= v < len(self.parts)):
                raise ValueError("unknown vertex")
            if self.parts[u] > self.parts[v]:
                u, v = v, u
            if self.parts[u] == self.parts[v]:
                raise ValueError("within-part edge")
            self.rows.append((u, v, blocks[self.parts[u], self.parts[v]]))

    def edge_type(self, row, seed):
        u, v, block = self.rows[row]
        a = toeplitz(u, self.input_bits, self.output_bits, seed)
        b = toeplitz(v, self.input_bits, self.output_bits, seed)
        return (block * self.palette + a) * self.palette + b

    def constraints(self):
        for mask in clique_free_masks(self.part_count, self.palette):
            for seed in range(self.seed_count):
                yield seed, mask

    def covers(self, row, constraint):
        seed, mask = constraint
        return mask & (1 << self.edge_type(row, seed)) == 0


def linear_decoder(output_bits, pin_limit):
    """Return input length and parity masks, uniform after at most pin_limit pins.

    Append a vector only if all members of its coset have weight > pin_limit.
    For q=8(r+b) the union of 2^(r-1) radius-b Hamming balls is smaller
    than the cube, so each extension exists. This exhaustive construction
    uses time 2^O(r+b).
    """
    if output_bits < 1 or pin_limit < 0:
        raise ValueError("output width must be positive and pin limit nonnegative")
    width = 8 * (output_bits + pin_limit)
    masks = []
    span = [0]
    for candidate in range(1, 1 << width):
        if all((candidate ^ word).bit_count() > pin_limit for word in span):
            masks.append(candidate)
            if len(masks) == output_bits:
                return width, tuple(masks)
            span += [candidate ^ word for word in span]
    raise AssertionError("Hamming-ball bound violated")


def decode(raw, masks):
    label = 0
    for bit, mask in enumerate(masks):
        label |= ((raw & mask).bit_count() % 2) << bit
    return label
