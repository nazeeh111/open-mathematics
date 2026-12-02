"""Test a necessary boundary-triangle cover condition for an interior edge budget."""
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

from verify import COUNTS, HERE, check


def primal_facets(rotation):
    face_of = {}
    count = 0
    for start, row in enumerate(rotation):
        for end in row:
            if (start, end) in face_of:
                continue
            u, v = start, end
            while (u, v) not in face_of:
                face_of[u, v] = count
                turn = rotation[v]
                u, v = v, turn[(turn.index(u) + 1) % 3]
            check((u, v) == (start, end), "face walk failed to close")
            count += 1
    facets = [tuple(sorted(face_of[v, w] for w in row))
              for v, row in enumerate(rotation)]
    check(len(set(facets)) == len(facets) and count == len(facets) // 2 + 2,
          "unexpected dual sphere")
    return facets, count


def cover(facets, size, budget):
    edges = {pair for facet in facets for pair in combinations(facet, 2)}
    missing = {e: 1 << j for j, e in enumerate(
        e for e in combinations(range(size), 2) if e not in edges)}
    options = []
    for facet in facets:
        candidates = set()
        for apex in range(size):
            if apex not in facet:
                needed = sum(missing.get(tuple(sorted((v, apex))), 0) for v in facet)
                candidates.add(needed)
        if 0 not in candidates:
            options.append(sorted(candidates))

    @lru_cache(None)
    def visit(chosen):
        best = None
        for row in options:
            if any(chosen & mask == mask for mask in row):
                continue
            moves = {chosen | mask for mask in row if (chosen | mask).bit_count() <= budget}
            if not moves:
                return False
            if best is None or len(moves) < len(best):
                best = moves
        return best is None or any(visit(move) for move in sorted(best))
    return visit(0)


def run(root, budget, order):
    name = f"nonham{order}m4.pc"
    hashes = {name: digest for digest, name in
              (line.split() for line in (HERE / "inputs.sha256").read_text().splitlines())}
    data = (root / name).read_bytes()
    check(sha256(data).hexdigest() == hashes[name], "unexpected catalogue digest")
    header = b">>planar_code<<"
    record = 1 + 4 * order
    check(data.startswith(header) and len(data) == len(header) + record * COUNTS[order],
          "unexpected input format")
    survivors = []
    for index in range(COUNTS[order]):
        offset = len(header) + record * index
        check(data[offset] == order, "wrong graph order")
        rotation = []
        for v in range(order):
            row = offset + 1 + 4 * v
            check(data[row + 3] == 0, "wrong row terminator")
            rotation.append(tuple(x - 1 for x in data[row:row+3]))
        facets, size = primal_facets(rotation)
        if cover(facets, size, budget):
            survivors.append(index + 1)
    print(f"order {order}, budget {budget}, {len(survivors)}/{COUNTS[order]} pass", flush=True)
    if survivors:
        print("passing record indices:", *survivors, flush=True)


if __name__ == "__main__":
    for order in map(int, sys.argv[3:]):
        run(Path(sys.argv[1]), int(sys.argv[2]), order)
