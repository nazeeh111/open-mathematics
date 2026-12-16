"""Forced terminal comparator pairs after six layers with twelve live wires."""
from itertools import combinations, product

from projections import require


def blocks(shift, count):
    if count == 7:
        starts = (4, 6)
    else:
        require(count == 8, "unknown insertion case")
        starts = (1, 5, 9)
    return {s+shift: 2 if count == 8 and s == 5 else 1 for s in starts}


def consistent(cases):
    """Check forced matching capacity only. Positions start at one."""
    pairs = set()
    need = {}
    for s, m in cases:
        for i, k in blocks(s, m).items():
            pairs.update((i, i+2))
            need[i] = max(k, need.get(i, 0))
    if any(x+1 in pairs for x in pairs):
        return False
    return all(need.get(x-2, 0)+need.get(x, 0) <= 2 for x in pairs)


def control():
    require(all(consistent(((s, m),)) for s in range(7) for m in (7, 8)),
            "one shift exceeds capacity")
    for i, j in combinations(range(7), 2):
        if j-i in (1, 3):
            require(not any(consistent(((i, m), (j, r))) for m, r in product((7, 8), repeat=2)),
                    "missed incompatible shifts")
    for high in product((0, 4), repeat=3):
        dest = [i+x for i, x in enumerate(high)]
        require(not any(consistent(zip(dest, counts)) for counts in product((7, 8), repeat=3)),
                "three pin counts survived")
    print("Two-pin and terminal-shift cases passed.", flush=True)


if __name__ == "__main__":
    control()
