"""Bounds for a Latin schedule of order eight with a specified middle transition."""


def partitions(mask):
    if mask == 0:
        yield ()
        return
    subset = mask
    while subset:
        if subset & -mask and subset.bit_count() >= 2:
            for rest in partitions(mask ^ subset):
                yield (subset,) + rest
        subset = (subset - 1) & mask


def unions(parts):
    result = [0]
    for part in parts:
        result += [x | part for x in result]
    return result


def main():
    parts = list(partitions(255))
    shapes = {}
    for p in parts:
        shapes[tuple(sorted(m.bit_count() for m in p))] = p
    best = 0
    for shape, center in sorted(shapes.items()):
        # Consecutive two-cycles on the same two men return a woman to a man.
        swaps = {x for x in center if x.bit_count() == 2}
        legal = [p for p in parts if not swaps.intersection(p)]
        masks = unions(center)
        signatures = {tuple(1 << sum(x & ~s == 0 for x in p) for s in masks)
                      for p in legal}
        value = max(sum(x * y for x, y in zip(a[::-1], b))
                    for a in signatures for b in signatures)
        best = max(best, value)
        print(shape, len(signatures), value)
    print('four-round upper bound', best, 'single central cycle upper bound', 2*best)


if __name__ == '__main__':
    main()
