"""Audit the 26-bit output by opposite extreme words of the serialized leaves.

The checker reads no implementation modules. Inputs are integers in
[0,2^26). A tree is 0, 1 or [coordinate,zero_child,one_child].
"""
from collections import Counter
import json
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ValueError(why)


def label(x):
    # This version uses masks and a positive-term table on four data bits.
    g = int(any(x & t == t for t in [3, 12, 48, 192]))
    y = int(all(x & t for t in [768, 3072]))
    a = int(any(x & t == t for t in [12288, 49152, 196608]))
    b = int(all(x & t for t in [786432, 3145728]))
    d = g + 2*y + 4*a + 8*b
    c = x >> 22
    if c.bit_count() == 2:
        rows = {3: (3, 5, 6), 5: (3, 9), 6: (3, 9, 10),
                9: (4, 8), 10: (7,), 12: (3, 9, 10)}
        return int(any(p & d == p for p in rows[c]))
    return int(c.bit_count() > 2)


def check(t):
    n = 26
    full = (1 << n)-1
    bits = (255, 15 << 8, 63 << 12, 15 << 18)
    stack = [(t, 0, 0)]
    stats = Counter()
    while stack:
        v, seen, high = stack.pop()
        if type(v) is int:
            require(v in (0, 1), 'bad leaf')
            # Lowest word at a 1-leaf, highest word at a 0-leaf.
            x = high if v == 1 else high | (full ^ seen)
            require(label(x) == v, 'invalid leaf prediction')
            depth = seen.bit_count()
            mass = 1 << (n-depth)
            stats['leaves'] += 1
            stats['depth'] = max(depth, stats['depth'])
            stats['positive_leaves'] += v
            stats['positive_words'] += v*mass
            stats['words'] += mass
            used = sum(1 << i for i, m in enumerate(bits) if seen & m)
            if not any(used & ~s == 0 for s in (7, 11, 12)):
                stats['crossing_leaves'] += 1
                stats['crossing_words'] += mass
            continue
        require(type(v) is list and len(v) == 3, 'node structure')
        i, l, h = v
        require(type(i) is int and 0 <= i < n and not (seen >> i & 1), 'invalid probe')
        j = 1 << i
        stack.extend(((h, seen | j, high | j), (l, seen | j, high)))
    require(stats['words'] == 1 << n, 'incorrect mass')
    return dict(stats)


def main():
    root = json.loads(Path(__file__).with_name('tree.json').read_text())
    info = check(root)
    require((info['leaves'], info['depth']) == (5092, 22), 'unexpected tree')
    # Verify that changing the first leaf and duplicating a path probe fail.
    arm = root
    while isinstance(arm[1], list):
        arm = arm[1]
    arm[1] ^= 1
    try:
        check(root)
    except ValueError as error:
        require(str(error) == 'invalid leaf prediction', 'bad mutation diagnosis')
    else:
        raise ValueError('wrong label survived')
    arm[1] ^= 1
    try:
        check([root[0], root, 0])
    except ValueError as error:
        require(str(error) == 'invalid probe', 'bad probe diagnosis')
    else:
        raise ValueError('repeated test survived')
    print(json.dumps(info, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
