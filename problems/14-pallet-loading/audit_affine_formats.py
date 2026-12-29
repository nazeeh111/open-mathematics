"""Check the source dimension example and optimized Python clock behavior."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import subprocess
import sys

from affine_projections import Formula
from audit_affine_projections import table_clauses
from audit_near_capacity import test
from narrow_projections import TernaryClock, reduce_bounded


def variable_dimension():
    count = feasible = 0
    for n in range(1, 4):
        size = 1 << n
        for table in range(1 << size):
            clauses = table_clauses(n, table)
            rows = [Counter() for _ in range(2*size + 2)]
            rows[0][0] = rows[-1][3] = 1
            for t in range(size):
                rows[2*t+1].update((0, 3))
                rows[2*t+2].update((0, 2))
            # These Boolean points are the integer points of the cube.
            for bits in product((0, 1), repeat=n):
                if all(sum(bits[abs(x)-1] if x > 0 else 1 - bits[-x-1]
                           for x in clause) >= 1 for clause in clauses):
                    index = 2 * int("".join(map(str, bits)), 2) + 1
                    rows[index][0] -= 1
                    rows[index][1] += 1
            assert all(v in (0, 1) for row in rows for v in row.values())
            active = [tuple(sorted(x for x, c in row.items() if c)) for row in rows]
            for k in (0, 1):
                indices = [i for i, row in enumerate(active) if any(x//2 == k for x in row)]
                assert indices == list(range(k, len(rows)-1+k))
            value = test(2, 3, 3*len(rows)-1, 0, active)
            assert value == (table == 0)
            count += 1
            feasible += value
    print("varying source dimension: truth tables, feasible", count, feasible)


def clock_data():
    # These checks are unconditional so the same code can be run under -O.
    for a, b in ((0, 1), (1, 1), (2, 1), (1, 2)):
        c = TernaryClock(a, b)
        times = [t for t in range(c.size) if all(
            any(t % p in res for p, res in clause) for clause in c.valid)]
        expected = [c.time(v) for v in product(*(range(q) for q in c.limits))]
        if times != expected or c.groups[0] != [3]:
            raise ValueError((a, b, c.groups, times, expected))
        print(a, b, c.groups, c.size, times)
    for f in (Formula("A", ((1,),)), Formula("AE", ((-1, 2),))):
        for mode in (False, True):
            p = reduce_bounded(f, mode)
            rows = list(p.records())
            if f.prefix == "A" and not mode and (p.layers, len(rows)) != (1785, 307):
                raise ValueError((p.layers, len(rows)))
            print(f.prefix, p.width, p.layers, len(rows), sha256(repr(rows).encode()).hexdigest())


def check_optimization():
    cmd = [sys.executable, "-B", str(Path(__file__).resolve()), "--clock-data"]
    normal = subprocess.check_output(cmd)
    optimized = subprocess.check_output([cmd[0], "-O", *cmd[1:]])
    if normal != optimized:
        raise ValueError("optimization changed clock groups, accepted times or records")
    print("ordinary and optimized Python: four clocks and four record lists identical")
    print(normal.decode(), end="")


if __name__ == "__main__":
    if sys.argv[1:] == ["--clock-data"]:
        clock_data()
    else:
        variable_dimension()
        check_optimization()
        print("All checks passed.")
