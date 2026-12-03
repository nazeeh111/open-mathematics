"""Direct cycle recount for each printed extremal thirteen-vertex completion."""
from pathlib import Path


def cycles(rows):
    total = 0
    n = len(rows)
    for root in range(n):
        future = list(range(root + 1, n))
        d = len(future)
        incoming = [sum(1 << j for j, v in enumerate(future) if rows[v] >> w & 1)
                    for w in future]
        starts = [rows[root] >> v & 1 for v in future]
        closes = [rows[v] >> root & 1 for v in future]
        paths = [[0] * d for _ in range(1 << d)]
        for mask in range(1, 1 << d):
            remaining = mask
            while remaining:
                bit = remaining & -remaining
                remaining -= bit
                j = bit.bit_length() - 1
                rest = mask ^ bit
                count = 0 if rest else starts[j]
                prev = rest & incoming[j]
                while prev:
                    last = prev & -prev
                    prev -= last
                    count += paths[rest][last.bit_length() - 1]
                paths[mask][j] = count
                if closes[j]:
                    total += count
    return total


def completion(base, shortcut):
    rows = list(base) + [1 << 12, 0]
    for i, row in enumerate(base):
        degree = row.bit_count()
        assert 4 <= degree <= 6
        if degree == 6 or (degree == 5 and shortcut >> i & 1):
            rows[11] |= 1 << i
        else:
            rows[i] |= 1 << 11
        if degree == 6 or (degree == 5 and not (shortcut >> i & 1)):
            rows[12] |= 1 << i
        else:
            rows[i] |= 1 << 12
    assert all(row.bit_count() == 6 for row in rows)
    return rows


if __name__ == "__main__":
    for line in Path(__file__).with_name("regular-completion.txt").read_text().splitlines():
        fields = line.split()
        family, predicted, shortcut = map(int, (fields[1], fields[5], fields[7]))
        rows = completion([int(value) for value in fields[9:]], shortcut)
        before = cycles(rows)
        rows[11] ^= 1 << 12
        rows[12] ^= 1 << 11
        after = cycles(rows)
        assert after - before == predicted
        print(family, before, after, predicted)
