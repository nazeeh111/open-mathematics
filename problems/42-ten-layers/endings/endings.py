"""Ordered types for the last two layers of a sorting network.

Each digit says how many wires a final block contains. A chain connects
successive blocks once each. D means two pairs joined by two comparisons.
A tuple lists components from left to right. All internal indices start at zero.
"""


def require(ok, message):
    if not ok:
        raise ValueError(message)


def width(seg):
    return 4 if seg == 'D' else sum(map(int, seg))


def parts(n, left=0):
    """Connected paths on exactly n wires. The left end can be prescribed."""
    for a in (left,) if left else (1, 2):
        b = a if n % 2 == 0 else 3 - a
        if n >= 3 and a+b <= n and not (n == 4 and a == 2):
            yield str(a) + '2'*((n-a-b)//2) + str(b)


def run(n, left=0):
    if not n:
        yield ()
    elif n <= 2:
        if not left:
            yield (str(n),)
    else:
        for k in range(3, n+1):
            for c in parts(k, left):
                for tail in run(n-k, 3-int(c[-1])):
                    yield (c,) + tail


def words(n):
    yield from run(n)
    for j in range(n-3):
        for first in run(j):
            for rest in words(n-4-j):
                yield first + ('D',) + rest


def catalogue(n):
    require(n > 0, 'positive width required')
    if n == 3:
        return [('12',)]
    return sorted(w for w in words(n) if w[0] != '21' and w[-1] != '12')


def reflect(w):
    return tuple(c[::-1] for c in reversed(w))


def layout(w):
    blocks, links = [], [0]
    for c in w:
        sizes = [2, 2] if c == 'D' else list(map(int, c))
        for i, v in enumerate(sizes):
            blocks.append(v)
            links.append(0 if i == len(sizes)-1 else 2 if c == 'D' else 1)
    return tuple(blocks), tuple(links)


def rows(w):
    a, b = layout(w)
    v, f, p = [], [], 0
    for i, k in enumerate(a):
        if k == 2:
            f.append((p, p+1))
        if b[i] == 1:
            v.append((p-1, p))
        if b[i] == 2:
            v.extend(((p-2, p+1), (p-1, p)))
        p += k
    return v, f


def profile(w):
    a, b = layout(w)
    counts = [1]
    for i, k in enumerate(a):
        if k == 2:
            s, t = b[i:i+2]
            counts.append(2 + s + t + s*t)
        counts.append(1 << b[i+1])
    return tuple(counts)


def act(x, edges):
    for i, j in edges:
        if (x >> i) & 1 and not ((x >> j) & 1):
            x ^= (1 << i) | (1 << j)
    return x


def backward(n, v, f):
    """All the binary words that these two rows send into sorted order."""
    x = {(1 << n) - (1 << j) for j in range(n+1)}
    for i, j in reversed(v + f):
        lo, hi = 1 << i, 1 << j
        x = {z for z in x if (z & (lo | hi)) != lo}
        x.update({z ^ lo ^ hi for z in x if (z & (lo | hi)) == hi})
    return x


def test(n, X, typ):
    """Find a placement of the bridging comparisons, keeping wire labels fixed."""
    a, b = layout(typ)
    require(sum(a) == n, 'width mismatch')
    levels = [set() for _ in range(n+1)]
    for x in X:
        levels[n-x.bit_count()].add(x)
    required, extra = [], []
    _, f = rows(typ)
    u = [False]*n
    k = 0
    for index, group in enumerate(a[:-1], 1):
        k += group
        base = (1 << n) - (1 << k)
        change = {x ^ base for x in levels[k] if x != base}
        if b[index] == 0:
            if change:
                return None
        elif b[index] == 1:
            left, right = range(k-group, k), range(k, k+a[index])
            if not change:
                extra.append((left, right))
                continue
            if len(change) != 1:
                return None
            pair = next(((i,j) for i in left for j in right
                         if ((1 << i) | (1 << j)) in change), None)
            if pair is None or u[pair[0]] or u[pair[1]]:
                return None
            u[pair[0]] = u[pair[1]] = True
            required.append(pair)
        else:
            for i, j in ((k, k+1), (k+1, k)):
                choice = [(k-2, i), (k-1, j)]
                if all(act(x, choice) == base for x in levels[k]):
                    required.extend(choice)
                    u[k-2:k+2] = [True]*4
                    break
            else:
                return None
    for left, right in extra:
        i = next(i for i in left if not u[i])
        j = next(j for j in right if not u[j])
        u[i] = u[j] = True
        required.append((i, j))
    # On a prefix image the uncovered levels suffice. This last check also
    # verifies every proposed placement directly.
    if any(act(x, required+f) != (1 << n) - (1 << (n-x.bit_count())) for x in X):
        return None
    return sorted(required), f

def profiles(n):
    """Retain the maximal supports of earlier links for each last matching."""
    by_last = {}
    for w in catalogue(n):
        v, f = rows(w)
        last = sum(1 << j for i, j in f)
        cross = 0
        for i, j in v:
            cross |= (1 << (j+1)) - (1 << (i+1))
        by_last.setdefault(last, set()).add(cross & ~last)
    return {(last, p) for last, group in by_last.items() for p in group
            if not any(p != q and not p & ~q for q in group)}


def from_opening(n, lines):
    """Return one successful ending for a genuine prefix, or None."""
    require(1 <= n <= 18, 'supported example widths are 1 through 18')
    x = set(range(1 << n))
    for line in lines:
        row, used = [], set()
        for pair in line.split():
            a, b = (int(t)-1 for t in pair.split(','))
            require(0 <= a < b < n and a not in used and b not in used, 'invalid row')
            row.append((a, b))
            used.update((a, b))
        x = {act(y, row) for y in x}
    counts = [0]*(n+1)
    for y in x:
        counts[n-y.bit_count()] += 1
    for w in catalogue(n):
        if any(k > m for k, m in zip(counts, profile(w))):
            continue
        result = test(n, x, w)
        if result is not None:
            return result
    return None


if __name__ == '__main__':
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('width', type=int)
    parser.add_argument('path', type=Path)
    parser.add_argument('--layers', type=int)
    args = parser.parse_args()
    text = args.path.read_text(encoding='ascii').splitlines()
    if args.layers is not None:
        require(0 <= args.layers <= len(text), 'wrong number of opening layers')
        text = text[:args.layers]
    ending = from_opening(args.width, text)
    if ending is None:
        print('No two-layer ending.')
    else:
        for layer in ending:
            print(' '.join(f'{i+1},{j+1}' for i, j in layer))
