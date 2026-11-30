#!/usr/bin/env python3
"""Check synthesized witnesses by inverse-image search and direct graph traversal."""

from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "search"))

from verify import image_of, reachable, shortest_avoiding, shortest_reset


def main(path):
    pending = []
    for line in path.read_text().splitlines():
        if line.startswith("hit "):
            pending.append(line.split()[1:])
        elif line.startswith("summary "):
            result = dict(field.split("=") for field in line.split()[1:])
            n = int(result["n"])
            cutoff = int(result["bound"])
            minimum_rank = int(result["min_rank"])
            assert len(pending) == int(result["hits"])
            for rows in pending:
                letters = [tuple(ord(q) - ord("a") for q in row) for row in rows]
                assert len(letters) == len(set(letters))
                assert all(len(row) == n and all(0 <= q < n for q in row)
                           and len(set(row)) >= minimum_rank for row in letters)
                assert all(len(reachable(letters, q)) == n for q in range(n))
                reset = shortest_reset(letters)
                assert reset is not None and len(image_of(letters, reset)) == 1
                avoiding = shortest_avoiding(letters, 0)
                assert avoiding is not None and len(avoiding) > cutoff
                assert 0 not in image_of(letters, avoiding)
                print(n, result["mode"], " ".join(rows), len(avoiding), avoiding, reset)
            pending.clear()
    assert not pending


if __name__ == "__main__":
    main(Path(sys.argv[1]))
