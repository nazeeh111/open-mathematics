"""Fit an ordinary tree from sensitivity sets and neighboring Fourier magnitudes.

Inputs and masks are packed integers. Membership oracles return bits and the
Fourier signs are (-1)**label. The guarantee assumes the routing and parity
conditions of the spectral path theorem.
"""
from fractions import Fraction
from math import ceil

from path_advice import compile_paths


def _log_upper(ratio):
    """Integer upper bound on the natural logarithm for ratio >= 1."""
    return ceil(ratio).bit_length()


def parameters(dimension, leaves, error, failure, max_neighbors):
    error, failure = Fraction(error), Fraction(failure)
    if dimension < 0 or leaves < 1 or max_neighbors < 0:
        raise ValueError("require nonnegative dimension and neighbor bound, positive leaves")
    if not 0 < error < 1 or not 0 < failure < 1:
        raise ValueError("error and failure must belong to (0,1)")
    depth = (ceil(8 * leaves / error) - 1).bit_length()
    threshold = Fraction(1, 1 << depth)
    width = min(dimension, depth + leaves.bit_length() - 1 + max_neighbors)
    # Simultaneous Hoeffding on depth-width trees, plus the rare-leaf indicator.
    tree_log_count = (1 << width) * _log_upper(2 * (dimension + 2))
    anchors = ceil(8 * (tree_log_count + _log_upper(6 / failure)) / error**2)
    # All frequency masks are fixed by the anchors before drawing this pool.
    mask_count = anchors * (dimension + 1)
    references = ceil(2 * _log_upper(6 * mask_count / failure) / (threshold / 16)**2)
    return threshold, width, anchors, references


def _query(oracle, point):
    label = oracle(point)
    if label not in (0, 1):
        raise ValueError("expected Boolean membership answer")
    return int(label)


def spectral_records(oracle, dimension, anchors, references, threshold, width):
    """Return retained (point, label, hint) records for supplied sample pools.

    references contains (point, binary label) pairs. Using the whole cube
    there makes the empirical Fourier magnitudes exact.
    """
    threshold = Fraction(threshold)
    if dimension < 0 or not 0 <= width <= dimension or not 0 < threshold <= 1:
        raise ValueError("invalid dimension, width, or threshold")
    samples = []
    for point, label in references:
        if point < 0 or point.bit_length() > dimension or label not in (0, 1):
            raise ValueError("invalid Fourier reference example")
        samples.append((point, 1 - 2 * label))
    if not samples:
        raise ValueError("Fourier reference pool is empty")
    magnitudes = {}

    def magnitude(mask):
        if mask not in magnitudes:
            signed_sum = sum(-sign if (point & mask).bit_count() % 2 else sign
                             for point, sign in samples)
            magnitudes[mask] = Fraction(abs(signed_sum), len(samples))
        return magnitudes[mask]

    result = []
    for x in anchors:
        if x < 0 or x.bit_length() > dimension:
            raise ValueError("anchor outside cube")
        label = _query(oracle, x)
        gradient = 0
        for i in range(dimension):
            bit = 1 << i
            if _query(oracle, x ^ bit) != label:
                gradient |= bit
        mass = magnitude(gradient)
        if mass < 3 * threshold / 4:
            continue
        hint = gradient
        for i in range(dimension):
            bit = 1 << i
            if abs(magnitude(gradient ^ bit) - mass) <= threshold / 4:
                hint |= bit
        if hint.bit_count() <= width:
            result.append((x, label, hint))
    return result


def learn_spectral_paths(oracle, dimension, leaves, error, failure, max_neighbors, *, rng):
    """Sample and compile. Enumerate either sample pool if enumeration is cheaper."""
    threshold, width, anchors, references = parameters(
        dimension, leaves, error, failure, max_neighbors)
    domain = 1 << dimension

    def points(count):
        if domain <= count:
            return range(domain)
        return [rng.getrandbits(dimension) for _ in range(count)]

    training = points(anchors)
    reference = ((x, _query(oracle, x)) for x in points(references))
    records = spectral_records(oracle, dimension, training, reference, threshold, width)
    return compile_paths(records, dimension, width)


def fit_private_literals(examples, dimension, threshold):
    """Fit a signed private-literal tree using only labeled uniform examples.

    threshold is the minimum routing leaf mass to retain. The paper
    specifies how many examples suffice to distinguish heavy moments.
    """
    from overlap import Leaf, Split

    samples = list(examples)
    if not samples or not 0 < threshold <= 1 or dimension < 1:
        raise ValueError("require labeled examples, a valid threshold and a positive dimension")
    if any(x < 0 or x.bit_length() > dimension or y not in (0, 1) for x, y in samples):
        raise ValueError("invalid example")

    def moment(mask):
        return Fraction(sum(1 - 2*(y ^ ((x & mask).bit_count() % 2))
                            for x, y in samples), len(samples))

    cells = []
    for i in range(dimension):
        first = moment(1 << i)
        if abs(first) < 3 * threshold / 4:
            continue
        path = {}
        for j in range(dimension):
            if j == i:
                continue
            pair = moment((1 << i) | (1 << j))
            if abs(abs(pair) - abs(first)) <= threshold / 4:
                path[j] = int((pair < 0) != (first < 0))
        cells.append((i, int(first < 0), path))
    if not cells:
        return Leaf(0)

    work = [cells]
    built = []
    while work:
        group = work.pop()
        if isinstance(group, int):
            one, zero = built.pop(), built.pop()
            built.append(Split(1 << group, zero, one))
        elif len(group) == 1:
            i, sign, _ = group[0]
            built.append(Split(1 << i, Leaf(sign), Leaf(1-sign)))
        else:
            for coord in group[0][2]:
                if all(coord in path for _, _, path in group):
                    zeros = [cell for cell in group if not cell[2][coord]]
                    ones = [cell for cell in group if cell[2][coord]]
                    if zeros and ones:
                        work.extend([coord, ones, zeros])
                        break
            else:
                # The sample did not certify a compatible separation.
                return Leaf(0)
    return built[0]
