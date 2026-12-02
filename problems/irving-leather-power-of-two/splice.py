"""Counts for a four-block splice of canonical XOR preference profiles."""
from math import comb


def round_masks(m, step):
    delta = step ^ (step + 1)
    pairs = [(1 << i) | (1 << (i ^ delta)) for i in range(m) if i < (i ^ delta)]
    unions = [0]
    for pair in pairs:
        unions += [s | pair for s in unions]
    return unions


def prefix_counts(m):
    # A chosen swap in the next layer needs both men in the previous layer.
    following = {0: 1}
    for step in reversed(range(m - 1)):
        following = {s: sum(v for t, v in following.items() if t & ~s == 0)
                     for s in round_masks(m, step)}
    return [sum(v for s, v in following.items() if s & ~allowed == 0)
            for allowed in range(1 << m)]


def analyze(m):
    f = prefix_counts(m)
    full = (1 << m) - 1
    aligned = sum((v * f[full ^ s]) ** 2 for s, v in enumerate(f))
    layer_bound = 0
    deficits = []
    for k in range(m + 1):
        a = sorted(v for s, v in enumerate(f) if s.bit_count() == k)
        b = sorted(v for s, v in enumerate(f) if s.bit_count() == m - k)
        assert len(a) == len(b) == comb(m, k)
        bound = sum((x * y) ** 2 for x, y in zip(a, b))
        attained = sum((v * f[full ^ s]) ** 2 for s, v in enumerate(f)
                       if s.bit_count() == k)
        deficits.append(bound - attained)
        layer_bound += bound
    print(f'm={m} block_count={f[-1]} aligned={aligned} '
          f'layer_bound={layer_bound} layer_gaps={deficits}')
    return f


if __name__ == '__main__':
    for size in (2, 4, 8, 16):
        analyze(size)
