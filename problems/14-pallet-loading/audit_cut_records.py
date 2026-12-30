"""All possible first cuts at integral coordinates. Python 3.10+, no dependencies."""
from functools import cache

from stair_records import board, cut_limit


@cache
def sum_profiles(first, second):
    out = [-1]*(len(first)+len(second)-1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            out[i+j] = max(out[i+j], x+y)
    return tuple(out)


def slicing(W, H, hor, ver):
    """Compute all counts from single-tile leaves and exact full cuts.

    A profile maps each attainable vertical count to the largest
    attainable horizontal count. An unused rectangle contributes (0,).
    Identical child profiles give identical alternatives.
    """
    profiles = {}
    for w in range(1, W+1):
        for h in range(1, H+1):
            if w < min(hor[0], ver[0]) or h < min(hor[1], ver[1]):
                profiles[w, h] = (0,)
                continue
            best = [int(w >= hor[0] and h >= hor[1])]
            if w >= ver[0] and h >= ver[1]:
                best.append(0)
            choices = {(profiles[i, h], profiles[w-i, h]) for i in range(1, w//2+1)}
            choices.update((profiles[w, j], profiles[w, h-j]) for j in range(1, h//2+1))
            for x, y in choices:
                values = sum_profiles(x, y)
                if len(values) > len(best):
                    best.extend([-1]*(len(values)-len(best)))
                for i, value in enumerate(values):
                    if value > best[i]:
                        best[i] = value
            assert min(best) >= 0
            profiles[w, h] = tuple(best)
    sum_profiles.cache_clear()
    return profiles[W, H]


def main():
    original = 0
    normalized = 0
    for d, g in ((3, 1), (3, 2), (3, 3), (3, 4), (3, 6), (4, 2), (4, 3),
                 (5, 2), (5, 3), (5, 4), (6, 2), (7, 2)):
        expected = tuple(cut_limit(d, g, ell) for ell in range(d*d*g+1))
        assert cut_limit(d, g, len(expected)) == -1
        compact = slicing(d*(d-1)*g, d*(d+2), (d, d), (d-1, d+1))
        assert compact == expected, (d, g, compact, expected)
        normalized += len(expected)
        if d <= 4:
            W, H, a, b = board(d, g)
            actual = slicing(W, H, (b, a), (a, b))
            assert actual == expected, (d, g, actual, expected)
            original += len(actual)
        print('d', d, 'g', g, 'counts', len(expected),
              'units', 'normalized and original' if d <= 4 else 'normalized', flush=True)
    print('All vertical counts checked. Original', original, 'normalized', normalized)


if __name__ == '__main__':
    main()
