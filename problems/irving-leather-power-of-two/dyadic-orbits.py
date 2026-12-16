"""Count hierarchical profiles and cross-check by an explicit group action."""
from functools import cache
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("enable assertions")
root = Path(__file__).resolve().parent


def classes(k):
    rows = [(1, 1, 1)]
    for j in range(1, k+1):
        periods = 1 << (k-j)
        higher = []
        for z, roots, fixed in rows:
            higher.append((2*z*z, roots*roots+z, fixed*fixed*z**periods))
            if roots:
                higher.append((2*z, 0, fixed*roots**periods))
        rows = higher
    n = 1 << k
    order = 2**(n-1)
    labeled = 2**((n-1)*(n-2)//6)
    assert rows[0][0] == order and rows[0][2] == labeled
    total = sum((order//z)*f for z, _, f in rows)
    assert all(order % z == 0 for z, _, _ in rows)
    assert total % order == 0
    return len(rows), labeled, total//order


@cache
def group(n):
    if n == 1:
        return [(0,)]
    m = n//2
    return [left+tuple(i+m for i in right) if side == 0 else
            tuple(i+m for i in left)+right
            for left, right, side in product(group(m), group(m), range(2))]


def inverse(g):
    p = [None]*len(g)
    for i, j in enumerate(g):
        p[j] = i
    assert None not in p
    return tuple(p)


@cache
def swaps(n):
    m = n//2
    return [tuple(i+m for i in g)+inverse(g) for g in group(m)]


def explicit(n):
    # Fixed paired permutations on each orbit of nodes at a given height.
    total = 0
    nonzero = 0
    for g in group(n):
        fixed = 1
        width = 2
        while width <= n and fixed:
            pending = set(range(0, n, width))
            while pending and fixed:
                a = min(pending)
                images = list(range(a, a+width))
                while True:
                    pending.remove(images[0]//width*width)
                    images = [g[i] for i in images]
                    if images[0]//width == a//width:
                        break
                p = [i-a for i in images]
                # Count involutions on this node commuting with the return map.
                count = 0
                for s in swaps(width):
                    for i, j in enumerate(s):
                        if p[j] != s[p[i]]:
                            break
                    else:
                        count += 1
                fixed *= count**(n//width)
            width *= 2
        total += fixed
        nonzero += fixed > 0
    assert len(group(n)) == len(set(group(n))) == 1 << (n-1)
    assert total % len(group(n)) == 0
    return total//len(group(n)), nonzero


def profile_check():
    rows = [s.split()[1:] for s in (root/'latin-maximizers.txt').read_text().splitlines()
            if s.startswith('schedule ')][-6:]
    assert len(rows) == 6
    for r in rows:
        assert len(r) == 8 and r[0] == '01234567'
        for t in range(1,8):
            width = 2*(t & -t)
            pair = [r[t-1].index(w) for w in r[t]]
            for i in range(0,8,width):
                assert tuple(z-i for z in pair[i:i+width]) in swaps(width)
    print("hierarchical Latin representatives", len(rows))


if __name__ == '__main__':
    profile_check()
    print("k surviving-classes labeled modulo-relabeling")
    for k in range(6):
        print(k, *classes(k), flush=True)
    print("n explicit-orbits group-elements-fixing-some-schedule")
    for k in range(5):
        cnt, nonzero = explicit(1 << k)
        assert cnt == classes(k)[2]
        print(1 << k, cnt, nonzero, flush=True)
