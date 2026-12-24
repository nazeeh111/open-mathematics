"""Check an attaining eleven-layer circuit on all binary inputs and the free subcube."""
from pathlib import Path
from basis import require
from tests import routed, run


def witness():
    text = (Path(__file__).resolve().parent/"example.txt").read_text("ascii")
    rows = []
    edges = []
    for line in text.splitlines():
        row = []
        used = set()
        for item in line.split():
            a, b = (int(x)-1 for x in item.split(","))
            require(0 <= a < b < 18 and a not in used and b not in used, "illegal pair")
            used.update((a, b))
            row.append((a, b))
        rows.append(row)
        if len(rows) <= 4:
            edges.extend(row)
    require(len(rows) == 11 and sum(map(len, rows)) == 84 and len(rows[0]) == 9, "example")
    component = {0}
    for _ in range(18):
        for a, b in edges:
            if a in component or b in component:
                component.update((a, b))
    require(len(component) == 18, "disconnected opening")
    fixed = (3, 4, 10, 11, 14)
    free = (1, 2, 6, 7, 12, 13, 17, 18)
    to = (5, 8, 7, 6, 13, 12, 11, 14)

    def mask(wires):
        return sum(1 << (i-1) for i in wires)

    require(routed(mask(free), mask(fixed), rows[:4]), "free positions meet")
    for a in range(256):
        x = mask(fixed) | mask(free[i] for i in range(8) if a >> i & 1)
        want = mask((9, 15, 16, 17, 18)) | mask(to[i] for i in range(8) if a >> i & 1)
        require(run(x, rows[:4]) == want, "wrong free wire map")
    # Simulate independent blocks of 4096 test words as bit columns.
    n, width = 18, 4096
    first = [sum(1 << x for x in range(width) if x >> i & 1) for i in range(12)]
    for hi in range(1 << (n-12)):
        original = first + [((1 << width)-1) * ((hi >> i) & 1) for i in range(n-12)]
        y = original.copy()
        for row in rows:
            for i, j in row:
                y[i], y[j] = y[i] & y[j], y[i] | y[j]
        require(all(not a & ~b for a, b in zip(y, y[1:])), "example fails")
        # Recover every output and compare with the exact sorted word.
        for lo in range(width):
            x = (hi << 12) | lo
            result = sum(((col >> lo) & 1) << i for i, col in enumerate(y))
            require(result == (1 << n)-(1 << (n-x.bit_count())), "wrong output")
    print("Eleven layers, 84 comparisons, 262144 inputs, 256 routing tests", flush=True)


if __name__ == "__main__":
    witness()
