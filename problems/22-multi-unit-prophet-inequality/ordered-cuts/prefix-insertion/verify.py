"""Check optimal prefix insertions against exact Bellman and prophet rewards."""
from fractions import Fraction as F
from itertools import product
from math import comb, prod


def moment(layers, mass):
    return sum(q * p for q, p in zip(layers, mass))


def advance(layers, rows):
    remaining = [row.copy() for row in rows]
    updated = [[F(0)] * len(layers) for _ in rows]
    for a in range(len(rows) - 1, 0, -1):
        mass = remaining[a]
        target = moment(layers, mass)
        for i in reversed(range(len(layers))):
            sent = min(target, mass[i])
            remaining[a - 1][i] += sent
            updated[a][i] = mass[i] - sent
            target -= sent
        assert target == 0
    updated[0] = remaining[0]
    return updated


def rewards(layers, mass):
    edges = sorted({F(0), F(1), *layers})
    return [(sum(p for q, p in zip(layers, mass) if q >= hi), hi - lo)
            for lo, hi in zip(edges, edges[1:])]


def check(layers, mass, k, limit):
    law = rewards(layers, mass)
    mean = moment(layers, mass)
    rows = [[F(0)] * len(layers) for _ in range(k)] + [mass.copy()]
    cost = k * mean
    values = [F(0)] * (k + 1)
    checks = 0
    for n in range(1, limit + 1):
        values = [F(0)] + [
            sum(p * max(values[j], x + values[j - 1]) for x, p in law)
            for j in range(1, k + 1)]
        if n < k:
            continue
        if n > k:
            rows = advance(layers, rows)
            cost += mean - moment(layers, rows[0])
        assert [sum(column) for column in zip(*rows)] == mass
        assert cost == values[k]
        if n <= 5:
            benchmark = sum(
                p * sum(min(k, j) * comb(n, j) * q**j * (1-q)**(n-j)
                        for j in range(n + 1))
                for q, p in zip(layers, mass))
            # Enumerate the prophet independently using draws from the reward law.
            prophet = sum(sum(sorted((v for v, _ in xs), reverse=True)[:k])
                          * prod(p for _, p in xs) for xs in product(law, repeat=n))
            assert prophet == benchmark
        checks += 1
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    counts = 0
    fixtures = [
        ([F(1, 2)], [F(1)]),
        ([F(1, 5), F(4, 5)], [F(1, 2), F(1, 2)]),
        ([F(0), F(1, 3), F(2, 3), F(1)], [F(2, 7), F(2, 7), F(1, 7), F(2, 7)]),
        ([F(0), F(1)], [F(2, 3), F(1, 3)]),
        ([F(1)], [F(1)]),
    ]
    for layers, mass in fixtures:
        for k in range(1, 7):
            counts += check(layers, mass, k, 14)
    print(f"{counts} exact horizon and capacity comparisons passed")
