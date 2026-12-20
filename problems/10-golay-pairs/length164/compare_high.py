"""Compare a fresh high-multiplicity scan with the relevant 164 records.

The complete archive audit in replay.py is separate. No balanced intervals
are required for this comparison. The optional samples check both mixed
orientations at the first interval, including their decoded output files.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions")

HERE = Path(__file__).resolve().parent


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(work, samples):
    build = read(work / "build.json")
    source = digest(HERE / "unbalanced.cpp")
    binary = digest(work / "bin" / "high")
    assert build["inputs"]["unbalanced.cpp"] == source
    assert build["binaries"]["high"] == binary
    with gzip.open(HERE / "certified" / "cover.jsonl.gz", "rt") as f:
        cover = [json.loads(line) for line in f]
    assert len(cover) == 1674
    high = {}
    for entry in cover:
        if entry["job"] == "high":
            a, b, u, lo, hi = entry["stats"][:5]
            name = f"{a}{b}{u}-{lo:08d}.json"
            assert lo < hi and name not in high
            high[name] = entry
    folder = work / "unbalanced"
    assert len(high) == 138 and set(high) == {p.name for p in folder.glob("*.json")}
    total = rows = 0
    for name, entry in high.items():
        job = read(folder / name)
        assert job["hashes"] == dict(source=source, binary=binary), name
        assert job["stats"] == entry["stats"], name
        assert sorted(job["rows"]) == sorted(entry["rows"]), name
        assert len(set(job["rows"])) == len(job["rows"]) == job["stats"][8], name
        total += job["stats"][5]
        rows += job["stats"][8]
    assert (total, rows) == (8583643134, 8472)
    print("high intervals", len(high), "masks", total, "raw rows", rows)

    if not samples:
        return
    required = {p: digest(HERE / p) for p in ("vector.cpp", "split.cpp")}
    assert all(build["inputs"][p] == h for p, h in required.items())
    required["mixed"] = digest(work / "bin" / "mixed")
    assert build["binaries"]["mixed"] == required["mixed"]
    for sw in (0, 1):
        root = work / "mixed" / f"{sw}-3-00000"
        job = read(root.with_suffix(".json"))
        body = gzip.decompress(root.with_suffix(".txt.gz").read_bytes())
        (entry,) = (r for r in cover if r["job"] == "mixed"
                    and r["stats"][:5] == [sw, 3, 34, 0, 1 << 25])
        assert all(job["hashes"][p] == h for p, h in required.items())
        assert job["stats"] == entry["stats"]
        assert hashlib.sha256(body).hexdigest() == job["sha256"] == entry["sha256"]
        assert body == b"" and not entry["rows"] and not entry["regular"]
        assert job["records"] == 0
        print("mixed orientation", sw, "prefixes", 1 << 25, "rows", 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path)
    parser.add_argument("--mixed-samples", action="store_true")
    args = parser.parse_args()
    compare(args.work, args.mixed_samples)
