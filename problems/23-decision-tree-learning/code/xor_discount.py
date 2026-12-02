"""Exact finite checks for discounted correlation and XOR gadget decoding."""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache

from overlap import Hypothesis, Leaf, Split


def _binary_table(labels):
    labels = tuple(labels)
    if not labels or len(labels) & (len(labels) - 1):
        raise ValueError("truth table length must be a positive power of two")
    if any(label not in (0, 1) for label in labels):
        raise ValueError("truth tables must have binary labels")
    return tuple(map(int, labels))


def discounted_value(labels, gamma):
    """Maximize E[gamma**depth * f_sign * tree_sign] under uniform inputs.

    The table uses binary labels indexed by integer points. Depth counts
    ordinary one-bit queries. The recurrence works over exact fractions.
    """
    labels = _binary_table(labels)
    gamma = Fraction(gamma)
    if not 0 <= gamma <= 1:
        raise ValueError("gamma must be in [0, 1]")

    @cache
    def value(table):
        stop = Fraction(abs(len(table) - 2 * sum(table)), len(table))
        best = stop
        for axis in range((len(table) - 1).bit_length()):
            bit = 1 << axis
            zero = tuple(label for point, label in enumerate(table) if not point & bit)
            one = tuple(label for point, label in enumerate(table) if point & bit)
            best = max(best, gamma * (value(zero) + value(one)) / 2)
        return best

    return value(labels)


@dataclass(frozen=True)
class DecodedTree:
    tree: Hypothesis
    retained_leaves: int


def decode_good_leaves(
    tree, base_dimension, gadget_labels, copies, threshold, gadget_assignment, *, default=0
):
    """Restrict XOR gadget coordinates and contract branches without good leaves.

    Base inputs occupy the low base_dimension bits of the original tree.
    The assignment packs the gadget copies starting at bit zero. A leaf is
    good if its path fixes at least threshold distinct gadget coordinates
    in total and forces each gadget's output. The default labels the output
    when no good leaf survives. The output tree has max(1, retained_leaves)
    leaves and agrees with the XOR-corrected original on each surviving
    good cell.
    """
    gadget_labels = _binary_table(gadget_labels)
    if min(base_dimension, copies, threshold) < 0:
        raise ValueError("dimension, copies, and threshold must be nonnegative")
    width = (len(gadget_labels) - 1).bit_length()
    gadget_dimension = width * copies
    if not 0 <= gadget_assignment < 1 << gadget_dimension:
        raise ValueError("gadget assignment is outside its cube")
    if default not in (0, 1):
        raise ValueError("default label must be binary")
    gadget_mask = (1 << width) - 1
    base_limit = 1 << base_dimension
    point_limit = base_limit << gadget_dimension
    assigned = gadget_assignment << base_dimension
    gadget_parity = 0
    for copy in range(copies):
        gadget_parity ^= gadget_labels[(gadget_assignment >> (width * copy)) & gadget_mask]

    @cache
    def forced(mask, bits):
        label = gadget_labels[bits]
        return all(label == other for point, other in enumerate(gadget_labels)
                   if point & mask == bits)

    def good(seen):
        if seen.bit_count() < threshold:
            return False
        for copy in range(copies):
            offset = width * copy
            mask = (seen >> offset) & gadget_mask
            bits = (gadget_assignment >> offset) & mask
            if not forced(mask, bits):
                return False
        return True

    work = [(tree, 0, 0, 0)]
    completed = []
    retained = 0
    while work:
        task = work.pop()
        if isinstance(task, int):
            one = completed.pop()
            zero = completed.pop()
            if zero is None:
                completed.append(one)
            elif one is None:
                completed.append(zero)
            else:
                completed.append(Split(task, zero, one))
            continue

        node, fixed, ones, seen = task
        while isinstance(node, Split):
            bit = node.variable
            if bit <= 0 or bit & (bit - 1) or bit >= point_limit:
                raise ValueError("query must be one coordinate in the full cube")
            if bit >= base_limit:
                seen |= bit >> base_dimension
                node = node.one if assigned & bit else node.zero
            elif fixed & bit:
                node = node.one if ones & bit else node.zero
            else:
                work.extend((bit, (node.one, fixed | bit, ones | bit, seen),
                             (node.zero, fixed | bit, ones, seen)))
                break
        else:
            if node.label not in (0, 1):
                raise ValueError("leaf label must be binary")
            if good(seen):
                completed.append(Leaf(int(node.label) ^ gadget_parity))
                retained += 1
            else:
                completed.append(None)

    decoded = completed[0]
    return DecodedTree(Leaf(int(default)) if decoded is None else decoded, retained)
