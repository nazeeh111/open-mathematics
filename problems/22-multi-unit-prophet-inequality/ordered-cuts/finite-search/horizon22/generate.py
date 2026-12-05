"""Discover the shorter policy and longer hard law for each uncovered capacity."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import gzip
import json
from verify import ARCHIVE, CAPACITIES, gap, search


def discover_record(capacity):
    for level in range(4):
        row = search["discover"](
            capacity, 22, 16 + 4 * level, 10**10, 3 + level, 55 + 20 * level,
            Fraction(1, 6000 * 4**level),
        )
        bound = gap(row)
        if bound > 0:
            print(capacity, search["decimal_outward"](bound, 12), flush=True)
            return row
    raise RuntimeError(f"Unseparated capacity {capacity}")


if __name__ == "__main__":
    with ProcessPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(discover_record, CAPACITIES))
    data = json.dumps(rows, separators=(",", ":")).encode()
    ARCHIVE.write_bytes(gzip.compress(data, mtime=0))
