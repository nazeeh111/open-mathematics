"""Check the two structural cases and optionally read plantri ASCII rotations."""

import argparse
import json
import sys
from collections import Counter
from pathlib import Path

from check import rotation_faces, truncate, validate
from one_high import one_high


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plantri", action="store_true")
    parser.add_argument("--save-example", type=Path)
    args = parser.parse_args()
    if args.plantri:
        counts = Counter()
        for line in sys.stdin:
            size, rows = line.split()
            rotation = [[ord(c) - ord("a") + 1 for c in row] for row in rows.split(",")]
            if sum(len(row) > 3 for row in rotation) != 1:
                continue
            faces = rotation_faces(rotation)
            mesh = one_high(faces)
            validate(faces, mesh)
            counts[int(size), mesh["apex_selection"]] += 1
        assert counts
        print("verified", sum(counts.values()), "maps:", dict(sorted(counts.items())))
        return

    points = [(0, 0, 0), (3, 0, 0), (3, 3, 0), (0, 3, 0), (1, 1, 3)]
    faces = [[0, 1, 2, 3]] + [[4, i, (i + 1) % 4] for i in range(4)]
    first = one_high(faces)
    assert first["apex_selection"] == "shared neighbor facet"
    print("Square pyramid:", validate(faces, first, points), "cells")
    p, f, _ = truncate(points, faces, set(range(4)))
    second = one_high(f)
    assert second["apex_selection"] == "interior dual edge"
    print("Truncated square pyramid:", validate(f, second, p), "cells")
    if args.save_example:
        args.save_example.write_text(json.dumps({"vertices": p, "facets": f}) + "\n")


if __name__ == "__main__":
    main()
