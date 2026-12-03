"""Run both 30-variable affine spaces and reconcile all retained masks."""

import argparse
import gzip
import json
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

from half_reflection import audit, factor_bases

from golay_support import remainder


def blocks(step):
    for start in range(0, 1 << 30, step):
        for branch in "fg":
            yield branch, start, min(start + step, 1 << 30)


def sweep(directory, executable, steps, jobs, step):
    def one(task):
        branch, start, stop = task
        output = directory / f"{branch}-{start}-{stop}.hits"
        # A supplied executable is always run. Collation alone reuses files.
        with output.with_suffix(".tmp").open("w") as out:
            run = subprocess.run(
                [str(executable), str(start), str(stop)],
                input=" ".join(f"{b:x}" for b in steps[branch]) + "\n",
                stdout=out,
                stderr=subprocess.PIPE,
                text=True,
                check=True,
            )
        reported = run.stderr.split()
        if (
            len(reported) != 4
            or list(map(int, reported[:2])) != [start, stop]
            or reported[3] != "feasible"
        ):
            raise ValueError(f"incomplete bounds {branch} {start} {stop}")
        tmp = output.with_suffix(".tmp")
        if len(tmp.read_text().splitlines()) != int(reported[2]):
            raise ValueError(f"incomplete output {branch} {start} {stop}")
        tmp.replace(output)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for _ in pool.map(one, blocks(step)):
            pass


def collate(directory, steps, step, repeating=False, record=None):
    seen = {"f": set(), "g": set()}
    branch_families = dict(zip("fg", (0x1B4E5B, 0x17CE7D)))
    history = sha256()
    shards = Counter()
    for branch, start, stop in blocks(step):
        path = directory / f"{branch}-{start}-{stop}.hits"
        payload = path.read_bytes()
        if payload and not payload.endswith(b"\n"):
            raise ValueError(f"incomplete shard {path}")
        history.update(
            f"{branch} {start} {stop} {sha256(payload).hexdigest()}\n".encode()
        )
        shards[branch] += 1
        last = start - 1
        initial, *directions = steps[branch]
        for line in payload.splitlines():
            index, hi, lo = map(int, line.split())
            assert start <= index < stop and index > last
            last = index
            gray = index ^ (index >> 1)
            b = initial
            while gray:
                b ^= directions[(gray & -gray).bit_length() - 1]
                gray &= gray - 1
            assert b == (hi << 64) | lo and b not in seen[branch]
            assert (
                remainder(
                    b if repeating else b ^ (b << 1) ^ (1 << 82),
                    branch_families[branch],
                )
                == 0
            )
            seen[branch].add(b)
    both = seen["f"] & seen["g"]
    for branch, other in [("f", "g"), ("g", "f")]:
        assert {
            b
            for b in seen[branch]
            if not remainder(
                b if repeating else b ^ (b << 1) ^ (1 << 82), branch_families[other]
            )
        } == both
    masks = seen["f"] | seen["g"]
    canonical = "".join(f"{b:x}\n" for b in sorted(masks)).encode()
    summary = dict(
        branch="repeating" if repeating else "complementary",
        shard_size=step,
        shards=dict(shards),
        indices_per_branch=1 << 30,
        normalized_union_size=2 * (1 << 30) - (1 << 20),
        feasible_by_branch={k: len(v) for k, v in seen.items()},
        feasible_intersection=len(both),
        mask_sha256=sha256(canonical).hexdigest(),
        shard_manifest_sha256=history.hexdigest(),
        **audit(masks, repeating, record),
    )
    return summary, canonical


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("directory", type=Path)
    cli.add_argument("--repeating", action="store_true")
    cli.add_argument(
        "--executable", type=Path, help="run the rank solver before collation"
    )
    cli.add_argument("--jobs", type=int, default=1)
    cli.add_argument("--shard-size", type=int, default=1 << 21)
    cli.add_argument(
        "--signs",
        type=Path,
        help="also save all ordinary parity certificates compressed with gzip",
    )
    cli.add_argument(
        "--masks", type=Path, help="also save the retained masks in numeric order"
    )
    args = cli.parse_args()
    assert args.jobs > 0 and 0 < args.shard_size <= 1 << 30
    args.directory.mkdir(exist_ok=True, parents=True)
    steps = dict(zip("fg", factor_bases(args.repeating), strict=True))
    if args.executable:
        sweep(
            args.directory, args.executable.resolve(), steps, args.jobs, args.shard_size
        )
    if args.signs:
        with (
            args.signs.open("wb") as raw,
            gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as f,
        ):
            result, masks = collate(
                args.directory, steps, args.shard_size, args.repeating, f.write
            )
    else:
        result, masks = collate(args.directory, steps, args.shard_size, args.repeating)
    if args.masks:
        args.masks.write_bytes(
            gzip.compress(masks, mtime=0) if args.masks.suffix == ".gz" else masks
        )
    print(json.dumps(result, sort_keys=True, indent=2))
