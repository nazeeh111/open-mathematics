"""Replay extension criteria and recount both boundary examples up to rotation."""
from itertools import combinations, product
from triangle_drift import cycle_counts


def tournament(n, rule):
    rows = [0] * n
    for i, j in combinations(range(n), 2):
        u, v = (i, j) if rule(i, j) else (j, i)
        rows[u] |= 1 << v
    return rows


def certificate(rows, u, v):
    incoming_v = sum(1 << i for i, row in enumerate(rows) if row >> v & 1)
    return bool(rows[u] >> v & 1 and not rows[u] & incoming_v
                and any(rows[v] >> i & 1 and row >> u & 1 for i, row in enumerate(rows)))


def tests():
    for q in (5, 7):
        last = (1 << q) - 1
        for a, b in product(range(last + 1), repeat=2):
            for edge in (False, True):
                def rule(i, j):
                    if j < q:
                        return j - i <= q // 2
                    if i == q:
                        return edge
                    return (a if j == q else b) >> i & 1
                rows = tournament(q + 2, rule)
                assert any(certificate(rows, i, (i+1) % q) for i in range(q))
        print("carousel", q, "extensions checked", 2 * (last + 1)**2)
    n = 6
    cyclic = 0
    for switch, word in product(range(1 << n), repeat=2):
        rows = tournament(n+1, lambda i, j: (word >> i & 1) if j == n
                          else not ((switch >> i ^ switch >> j) & 1))
        if len(set(row.bit_count() for row in rows)) == len(rows):
            continue
        cyclic += 1
        assert any(certificate(rows, i, j) for i in range(n+1) for j in range(n+1))
    print("switched chain plus vertex", 4096, "cyclic", cyclic)


def boundary(rows, expected):
    n = len(rows)
    assert rows == tournament(n, lambda i, j: rows[i] >> j & 1)
    mask = (1 << len(expected)) - 1
    assert [row & mask for row in rows[:len(expected)]] == expected
    counts = cycle_counts(rows)
    deltas = []
    for i, j in combinations(range(n), 2):
        u, v = (i, j) if rows[i] >> j & 1 else (j, i)
        assert any(rows[u] >> x & 1 and rows[x] >> v & 1 for x in range(n))
        other = rows.copy()
        other[i] ^= 1 << j
        other[j] ^= 1 << i
        deltas.append(sum(cycle_counts(other)) - sum(counts))
    print("rows", rows, "base by length", counts[3:], "total", sum(counts))
    print("lexicographic unordered-pair deltas", deltas, "strict descents", sum(d < 0 for d in deltas))


if __name__ == "__main__":
    tests()
    boundary([180,137,114,69,170,74,147,44],
             tournament(6, lambda i, j: not ((10 >> i ^ 10 >> j) & 1)))
    boundary([134,108,184,113,35,193,21,90], tournament(5, lambda i, j: j-i <= 2))
