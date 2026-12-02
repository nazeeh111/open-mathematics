"""Encode indexed labels in mask parities and decode an ordinary binary tree."""

import random

from orbit_learner import Tree


def _validate_dimensions(n, m, w):
    if n < 0 or m < 1 or w < 1:
        raise ValueError("require n >= 0, m >= 1, and w >= 1")


def indexed_oracle(n, m, w, label_oracle):
    """Encode a label in range(m) as a sign using exactly one label query.

    The packed input contains n original bits followed by m disjoint mask
    blocks of width w. Even parity gives +1 and odd parity gives -1.
    """
    _validate_dimensions(n, m, w)
    original_mask = (1 << n) - 1
    block_mask = (1 << w) - 1

    def encoded(point):
        label = label_oracle(point & original_mask)
        if not 0 <= label < m:
            raise ValueError("label must be an index in range(m)")
        block = point >> (n + w * label) & block_mask
        return 1 - 2 * (block.bit_count() & 1)

    return encoded


def candidate_tree(n, m, w, hypothesis, max_depth, seed):
    """Return an x-tree whose leaves list mask blocks fully read on the path.

    Fixed mask queries and repeated x queries are suppressed in the result.
    Every query of the original path counts toward max_depth.
    """
    _validate_dimensions(n, m, w)
    if max_depth < 0 or not 0 <= seed < 1 << (m * w):
        raise ValueError("invalid depth cap or mask seed")
    block_mask = (1 << w) - 1

    def visit(node, depth, fixed, ones, read):
        if node.bit < 0:
            candidates = tuple(
                block for block in range(m)
                if (read >> (w * block)) & block_mask == block_mask
            )
            return Tree(label=candidates)
        if depth >= max_depth:
            return Tree(label=())
        bit = node.bit
        if bit >= n + m * w:
            raise ValueError("hypothesis queries past the encoded input")
        if bit >= n:
            position = 1 << (bit - n)
            child = node.one if seed & position else node.zero
            return visit(child, depth + 1, fixed, ones, read | position)
        position = 1 << bit
        if fixed & position:
            return visit(node.one if ones & position else node.zero, depth + 1,
                         fixed, ones, read)
        return Tree(
            bit=bit,
            zero=visit(node.zero, depth + 1, fixed | position, ones, read),
            one=visit(node.one, depth + 1, fixed | position, ones | position, read),
        )

    return visit(hypothesis, 0, 0, 0, 0)


def decode_tree(n, m, w, hypothesis, max_depth, rng=None, *, mask_seed=None, default=0):
    """Decode a sign-valued ordinary tree into an explicit indexed-label tree.

    First sample the candidate-list seed. For each nonempty candidate leaf,
    use an independent uniform mask per code bit, together with its paired
    translation. A translation toggles the first bit of exactly the blocks
    whose index within the leaf's candidate list has that code bit set.

    If H has L leaves, the result has at most
    L**(1+2*ceil(log2(max(2,floor(max_depth/w))))) leaves.
    """
    _validate_dimensions(n, m, w)
    if not 0 <= default < m:
        raise ValueError("default must be an index in range(m)")
    rng = random.Random() if rng is None else rng
    if mask_seed is None:
        mask_seed = rng.getrandbits(m * w)
    first = candidate_tree(n, m, w, hypothesis, max_depth, mask_seed)

    def run_at_mask(node, seed, fixed, ones, continuation):
        if node.bit < 0:
            if node.label not in (-1, 1):
                raise ValueError("binary hypothesis labels must be -1 or +1")
            return continuation(node.label, fixed, ones)
        bit = node.bit
        if bit >= n + m * w:
            raise ValueError("hypothesis queries past the encoded input")
        if bit >= n:
            child = node.one if seed >> (bit - n) & 1 else node.zero
            return run_at_mask(child, seed, fixed, ones, continuation)
        position = 1 << bit
        if fixed & position:
            return run_at_mask(node.one if ones & position else node.zero, seed,
                               fixed, ones, continuation)
        return Tree(
            bit=bit,
            zero=run_at_mask(node.zero, seed, fixed | position, ones, continuation),
            one=run_at_mask(node.one, seed, fixed | position, ones | position, continuation),
        )

    def attach(candidates, fixed, ones):
        if not candidates:
            return Tree(label=default)
        bits = (max(2, len(candidates)) - 1).bit_length()
        pairs = []
        for bit in range(bits):
            seed = rng.getrandbits(m * w)
            toggle = sum(1 << (w * block) for j, block in enumerate(candidates) if j >> bit & 1)
            pairs.append((seed, seed ^ toggle))

        def recover(bit, index, seen, values):
            if bit == len(pairs):
                return Tree(label=candidates[index] if index < len(candidates) else default)
            seed, translated = pairs[bit]
            if seed == translated:
                return recover(bit + 1, index, seen, values)

            def after_first(label, first_seen, first_values):
                def after_second(other, second_seen, second_values):
                    code = index | ((label != other) << bit)
                    return recover(bit + 1, code, second_seen, second_values)

                return run_at_mask(hypothesis, translated, first_seen, first_values, after_second)

            return run_at_mask(hypothesis, seed, seen, values, after_first)

        return recover(0, 0, fixed, ones)

    def replace(node, fixed, ones):
        if node.bit < 0:
            return attach(node.label, fixed, ones)
        position = 1 << node.bit
        return Tree(
            bit=node.bit,
            zero=replace(node.zero, fixed | position, ones),
            one=replace(node.one, fixed | position, ones | position),
        )

    return replace(first, 0, 0)


def learn_indexed(n, m, w, label_oracle, binary_learner, max_depth, rng=None, **decode_options):
    """Call binary_learner(encoded_dimension, encoded_oracle), then decode."""
    encoded = indexed_oracle(n, m, w, label_oracle)
    hypothesis = binary_learner(n + m * w, encoded)
    return decode_tree(n, m, w, hypothesis, max_depth, rng, **decode_options)


def _leaf_count(node):
    stack, leaves = [node], 0
    while stack:
        current = stack.pop()
        if current.bit < 0:
            leaves += 1
        else:
            stack.extend((current.zero, current.one))
    return leaves


def _reduced_prefix(node, cap):
    """Suppress repeat queries before charging depth; prune with a +1 default."""
    work = [(1, node, 0, 0, 0)]
    children = []
    completed = {}
    while work:
        slot, current, fixed, ones, depth = work.pop()
        while current.bit >= 0 and (fixed >> current.bit) & 1:
            current = current.one if (ones >> current.bit) & 1 else current.zero
        if current.bit < 0 or depth >= cap:
            label = current.label if current.bit < 0 else 1
            completed[slot] = Tree(label=label)
        else:
            position = 1 << current.bit
            children.append((slot, current.bit))
            work.append((2 * slot + 1, current.one, fixed | position, ones | position, depth + 1))
            work.append((2 * slot, current.zero, fixed | position, ones, depth + 1))
    for slot, bit in reversed(children):
        completed[slot] = Tree(bit=bit, zero=completed.pop(2 * slot),
                              one=completed.pop(2 * slot + 1))
    return completed[1]


def multiclass_from_binary(n, m, size, epsilon, label_oracle, binary_learner, rng=None):
    """Confidence-amplified conditional reduction; binary_learner is required.

    The callback takes (dimension, sign_oracle, leaf_budget, error) and gets
    fresh independent internal randomness on each call. Labels are 0,...,m-1.
    """
    from fractions import Fraction
    from math import ceil

    epsilon = Fraction(epsilon)
    if n < 0 or m < 1 or size < 1 or not 0 < epsilon < 1:
        raise ValueError("invalid dimension, label count, leaf budget or error")
    if m == 1:
        return Tree(label=0)
    rng = random.Random() if rng is None else rng
    label_bits = (m - 1).bit_length()
    eta = epsilon / (16 * (4 + 4 * label_bits))
    width = (n + m + size + ceil(1 / epsilon) + 1).bit_length()
    encoded = indexed_oracle(n, m, width, label_oracle)
    candidates = []
    for _ in range(4):
        binary = binary_learner(n + m * width, encoded, size << width, eta)
        depth = (ceil(_leaf_count(binary) / eta) - 1).bit_length()
        prefix = _reduced_prefix(binary, depth)
        candidates.append(decode_tree(n, m, width, prefix, depth, rng))

    mistakes = [0] * len(candidates)
    # 40 > 8 ln(128). A common independent validation sample suffices.
    for _ in range(ceil(40 / epsilon**2)):
        point = rng.getrandbits(n)
        actual = label_oracle(point)
        for index, tree in enumerate(candidates):
            mistakes[index] += tree(point) != actual
    return candidates[min(range(4), key=mistakes.__getitem__)]


def certify_cells(n, cells, tree, abstain=-1):
    """Verify each predicted cell by its mask/value literals on the output path.

    cells is an explicit disjoint cover indexed from zero. An erroneous
    prediction becomes an abstention. The returned tree has ordinary bit nodes.
    """
    if n < 0 or 0 <= abstain < len(cells):
        raise ValueError("invalid dimension or abstention label")
    for mask, value in cells:
        if not 0 <= mask < 1 << n or value < 0 or value & ~mask:
            raise ValueError("invalid subcube mask/value")

    def visit(node, fixed, ones):
        while node.bit >= 0:
            if node.bit >= n:
                raise ValueError("tree bit exceeds dimension")
            pos = 1 << node.bit
            if not fixed & pos:
                return Tree(bit=node.bit, zero=visit(node.zero, fixed | pos, ones),
                            one=visit(node.one, fixed | pos, ones | pos))
            node = node.one if ones & pos else node.zero
        if not 0 <= node.label < len(cells):
            return Tree(label=abstain)
        mask, value = cells[node.label]
        if (ones ^ value) & fixed & mask:
            return Tree(label=abstain)
        result = Tree(label=node.label)
        remaining = mask & ~fixed
        while remaining:
            pos = remaining & -remaining
            remaining ^= pos
            reject = Tree(label=abstain)
            if value & pos:
                result = Tree(bit=pos.bit_length() - 1, zero=reject, one=result)
            else:
                result = Tree(bit=pos.bit_length() - 1, zero=result, one=reject)
        return result

    return visit(tree, 0, 0)
