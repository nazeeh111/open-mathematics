"""Discover rational certificates for the finite triangle with at most two workers."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from fractions import Fraction as Q
from pathlib import Path

from verify import ARCHIVE, required_games, required_pairs
from search import discover, replay


def find(game, refined=False):
    k, n = game
    settings = (20, 5, 75, Q(1, 30_000)) if refined else (14, 3, 40, Q(1, 3_000))
    grid, refinements, passes, tolerance = settings
    witness = discover(k, n, grid, 10**9, refinements, passes, tolerance)
    return game, witness


def save(certificates):
    data = json.dumps(
        [certificates[game] for game in sorted(certificates)],
        separators=(",", ":"),
    ).encode()
    ARCHIVE.write_bytes(gzip.compress(data, compresslevel=9, mtime=0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=2)
    args = parser.parse_args()

    checkpoint = Path(__file__).with_name(".discovery.jsonl")
    certificates = {}
    if checkpoint.exists():
        for line in checkpoint.read_text().splitlines():
            entry = json.loads(line)
            certificates[entry["k"], entry["n"]] = entry

    with ProcessPoolExecutor(max_workers=args.jobs) as executor, checkpoint.open("a") as stream:
        remaining = [game for game in required_games() if game not in certificates]
        for index, (game, entry) in enumerate(executor.map(find, remaining), 1):
            certificates[game] = entry
            stream.write(json.dumps(entry, separators=(",", ":")) + "\n")
            stream.flush()
            if index % 8 == 0:
                print(f"Discovered {index}/{len(remaining)} remaining games.", flush=True)

        intervals = {game: replay(entry)[2:] for game, entry in certificates.items()}
        affected = set()
        for k, t in required_pairs():
            short_lower, short_upper = intervals[k, t]
            long_lower, long_upper = intervals[k, t + 1]
            if long_lower > short_upper:
                save(certificates)
                raise SystemExit(f"Strict violation certified at {(k, t)}.")
            if short_lower <= long_upper:
                affected.update(((k, t), (k, t + 1)))
        print(f"Refining {len(affected)} affected games.", flush=True)

        for game, entry in executor.map(find, sorted(affected), [True] * len(affected)):
            certificates[game] = entry
            stream.write(json.dumps(entry, separators=(",", ":")) + "\n")
            stream.flush()

    save(certificates)
    checkpoint.unlink()


if __name__ == "__main__":
    main()
