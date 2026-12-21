"""Check the example that passes all single exterior changes at width eighteen."""
from pathlib import Path

from centres import require
from positive import read


def simulate(x, row):
    for a, b in row:
        if x & a and not x & b:
            x ^= a | b
    return x


def audit(file):
    rows = read(file)
    require(len(rows) == 10 and sum(map(len, rows)) == 79, "wrong dimensions")
    for row in rows:
        ends = set()
        for a, b in row:
            require(0 <= a < b < 18 and a not in ends and b not in ends, "bad gate")
            ends.update((a, b))
    middle = set(range(4, 13))
    outer = set(range(18))-middle
    for i in outer:
        contacts = [v if u == i else u for row in rows[:2] for u, v in row if i in (u, v)]
        require(len(set(contacts)) == 2 and set(contacts) <= middle, "wrong opening")
    early = [(1 << i, 1 << j) for row in rows[:2] for i, j in row]
    late = [(1 << i, 1 << j) for row in rows[2:] for i, j in row]
    # Count preimages with scalar compare-exchanges on the entire input cube.
    counts = {}
    for x in range(1 << 18):
        y = simulate(x, early)
        counts[y] = counts.get(y, 0)+1
    mask = (1 << 18)-(1 << 13)
    table = [[0]*4 for _ in range(10)]
    for y, mult in counts.items():
        e = ((y & 15) | (~y & mask)).bit_count()
        z = simulate(y, late)
        failed = z != (1 << 18)-(1 << (18-y.bit_count()))
        table[e][0] += 1
        table[e][1] += mult
        if failed:
            table[e][2] += 1
            table[e][3] += mult
    require(table[0] == [512, 77616, 0, 0] and table[1] == [1152, 95676, 0, 0],
            "failure on the prescribed restrictions")
    require(table[2] == [1280, 59040, 44, 1864] and sum(r[3] for r in table) == 7363,
            "unexpected error distribution")
    print("Width 18 by exterior changes", table, flush=True)
    return table


if __name__ == "__main__":
    audit(Path(__file__).with_name("exterior18.txt"))
