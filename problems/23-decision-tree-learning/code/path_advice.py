"""Compile unordered hints on labeled examples to an ordinary Boolean tree."""

from overlap import Leaf, Split


def compile_paths(examples, dimension, width):
    """Each example is (point, binary label, suggested coordinate bitmask).

    At every node choose the cheaper of a majority leaf and a split that
    drops records missing that coordinate. Stop ties favor the leaf.
    """
    if dimension < 0 or not 0 <= width <= dimension:
        raise ValueError("require 0 <= width <= dimension")
    rows = list(examples)
    if any(x < 0 or x.bit_length() > dimension or y not in (0, 1)
           or hint < 0 or hint.bit_length() > dimension
           or hint.bit_count() > width for x, y, hint in rows):
        raise ValueError("invalid example or oversized hint")
    work = [rows]
    built = []
    while work:
        task = work.pop()
        if isinstance(task, int):
            one = built.pop()
            zero = built.pop()
            built.append(Split(task, zero, one))
            continue
        positives = sum(y for _, y, _ in task)
        mistakes = min(positives, len(task) - positives)
        counts = {}
        if mistakes:
            for _, _, mask in task:
                while mask:
                    bit = mask & -mask
                    counts[bit] = counts.get(bit, 0) + 1
                    mask ^= bit
        bit = max(counts, key=counts.get) if counts else 0
        if not bit or len(task) - counts[bit] >= mistakes:
            built.append(Leaf(int(positives > len(task) - positives)))
            continue
        children = [[], []]
        for x, y, mask in task:
            if mask & bit:
                children[bool(x & bit)].append((x, y, mask ^ bit))
        work.extend((bit, children[1], children[0]))
    return built[0]


def approximate_certificate(query, dimension, anchor, error, failure, *, rng):
    """Return a mask of bits fixed to anchor values. Uses only membership queries."""
    from fractions import Fraction
    from math import ceil

    if dimension < 0 or anchor < 0 or anchor.bit_length() > dimension:
        raise ValueError("anchor must belong to the cube")
    if not 0 < error < 1 or not 0 < failure < 1:
        raise ValueError("error and failure must belong to (0, 1)")
    batches = ceil(2 * (dimension + 1) / Fraction(failure)).bit_length()
    samples = ceil(batches / Fraction(error))
    free = (1 << dimension) - 1
    fixed = 0
    label = query(anchor)
    while free:
        for _ in range(samples):
            difference = rng.getrandbits(dimension) & free
            if query(anchor ^ difference) != label:
                break
        else:
            break
        # A later deletion can make an earlier coordinate removable again.
        changed = True
        while changed:
            changed = False
            candidates = difference
            while candidates:
                bit = candidates & -candidates
                candidates ^= bit
                if query(anchor ^ (difference ^ bit)) != label:
                    difference ^= bit
                    changed = True
        fixed |= difference
        free ^= difference
    return fixed
