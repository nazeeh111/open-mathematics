"""Classify paired patterns compatible with the 5-letter Dejean inequalities."""
from math import gcd

def pairings(n):
    if not n:
        yield ()
        return
    for tail in pairings(n - 1):
        for i in range(len(tail) + 1):
            yield (n - 1,) + tail[:i] + (n - 1,) + tail[i:]


def normalize(word):
    names = {}
    return tuple(names.setdefault(a, len(names)) for a in word)


def rows(p, scale=4):
    n = len(p) // 2
    for i in range(len(p) - 1):
        for j in range(i + 1, len(p)):
            if p[j] != p[i]:
                continue
            gap = p[i:j]
            repeated = []
            for x, y in zip(p[i:], p[j:]):
                if x != y:
                    break
                repeated.append(x)
                yield tuple(gap.count(k) - scale * repeated.count(k)
                            for k in range(n))


def feasible(inequalities, n):
    """Exact Fourier–Motzkin elimination, with each length at least one."""
    current = {tuple(row) + (0,) for row in inequalities}
    for i in range(n):
        current.add(tuple(int(i == j) for j in range(n)) + (-1,))
    while n:
        n -= 1
        positive = [row for row in current if row[0] > 0]
        negative = [row for row in current if row[0] < 0]
        next_rows = {row[1:] for row in current if not row[0]}
        for p in positive:
            for q in negative:
                row = tuple(p[0] * b - q[0] * a for a, b in zip(p[1:], q[1:]))
                d = gcd(*row)
                if d:
                    next_rows.add(tuple(a // d for a in row))
        if any(row[-1] < 0 and all(a <= 0 for a in row[:-1]) for row in next_rows):
            return False
        current = next_rows
    return True


def display(p):
    return ''.join(chr(ord('A') + x) for x in p)


if __name__ == '__main__':
    for n in range(1, 6):
        winners = [normalize(p) for p in pairings(n) if feasible(tuple(rows(p)), n)]
        print(f'{n}: {len(winners)}')
        if n == 5:
            for p in sorted(winners):
                print(display(p))
