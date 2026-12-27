"""Certify every one-row projection followed by a different row deletion.

By default only the original rows are normalized individually. Use
--raw to skip that step. All scores and ratios
use column whitening after the specified operations. The full grid is
finite. Optional checkpoint files permit restart without losing row pairs.
"""

import argparse
import hashlib
import json
import os
import sys
import tempfile
from itertools import combinations
from math import comb, isqrt, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crowding"))
from profile_frames import bits, check, masks, score, squared_minors


def coordinates(n, k):
    return [
        (sum(1 << i for i in choice), choice)
        for j in range(k + 1)
        for choice in combinations(range(n), j)
    ]


def restrict(p, n, pivot, drop, coords):
    """Condition the row-volume identity on including pivot and excluding drop."""
    rest = [1 << i for i in range(n) if i not in (pivot, drop)]
    q = {}
    for mask, choice in coords:
        s = (1 << pivot) | sum(rest[i] for i in choice)
        z = p[s] - p.get(s | (1 << drop), 0)
        check(z > 0, "nonpositive minor")
        q[mask] = z
    return q


def ratios(p, m, den):
    """Two outward rounded ratios corresponding to codimensions 1 and 2."""
    scale = 10**5 * (m + 1) * den
    sums = [0] * 5
    for s, x in p.items():
        h = m - s.bit_count()
        if 1 <= h <= 4:
            sums[h] += isqrt(scale * scale * p[0] // x)
    bounds = []
    for h in (1, 2):
        u = comb(2 * m - 1, m - h)
        v = comb(2 * m - 1, m - h - 2)
        a, b = sums[h], sums[h + 2]
        bounds.append(
            [
                den * m * u * b // (h * v * (a + u)),
                -(-den * m * u * (b + v) // (h * v * a)),
            ]
        )
    return bounds


def item(p, dim, den):
    cert = score(p, 2 * dim - 1, dim, den)
    return {"lo": cert["lo"], "witness": cert["witness"], "ratios": ratios(p, dim, den)}


def commit(path, data):
    """Write in the same directory and only publish a complete, new record."""
    if path.exists():
        check(path.read_bytes() == data, "different existing file")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as out:
        out.write(data)
        tmp = Path(out.name)
    try:
        try:
            os.link(tmp, path)
        except FileExistsError:
            check(path.read_bytes() == data, "concurrent incompatible record")
    finally:
        tmp.unlink()


def raw(data):
    return (json.dumps(data, indent=2) + "\n").encode("utf8")


def packed(record, folder):
    # This checks accidental damage, not mathematical correctness.
    return raw(
        {
            "record": record,
            "digest": hashlib.sha256(folder.name.encode() + raw(record)).hexdigest(),
        }
    )


def unnormalize(p, rows, n, m):
    """Undo the row normalization at the top level and sum to all subsets."""
    norm = {1 << j: sum(v * v for v in row) for j, row in enumerate(rows)}
    everything = (1 << n) - 1
    for b in masks(n, m):
        p[b], remainder = divmod(p[b], prod(norm[j] for j in bits(everything ^ b)))
        check(not remainder, "top-level normalization")
    for k in range(m - 1, -1, -1):
        for s in masks(n, k):
            p[s], remainder = divmod(sum(p[s | i] for i in bits(everything ^ s)), m - k)
            check(not remainder and p[s] > 0, "raw volume recurrence")


def analyze(rows, digits=10, checkpoint=None, raw_input=False):
    check(type(digits) is int and digits > 0, "positive decimal precision")
    p = squared_minors(rows)
    n = len(rows)
    m = (n + 1) // 2
    check(m >= 5, "need input dimension at least five")
    if raw_input:
        unnormalize(p, rows, n, m)
    d = m - 1
    den = 10**digits
    result = {
        "format": "bw-restrictions-raw-v1" if raw_input else "bw-restrictions-v1",
        "rows": rows,
        "den": den,
        "initial": item(p, m, den),
    }
    coords = coordinates(n - 2, d)
    if checkpoint is not None:
        folder = (
            Path(checkpoint)
            / hashlib.sha256(b"checkpoint-v2" + raw(result)).hexdigest()
        )
        folder.mkdir(parents=True, exist_ok=True)
    records = []
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if checkpoint is not None:
                path = folder / f"{i}-{j}.json"
                if path.exists():
                    data = path.read_bytes()
                    rec = json.loads(data)["record"]
                    check(data == packed(rec, folder), "damaged checkpoint")
                    check(
                        rec.get("pivot") == i and rec.get("omit") == j,
                        "checkpoint pair",
                    )
                    records.append(rec)
                    continue
            q = restrict(p, n, i, j, coords)
            rec = {"pivot": i, "omit": j, **item(q, d, den)}
            if checkpoint is not None:
                commit(path, packed(rec, folder))
            records.append(rec)
    low = max(r["lo"] for r in records)
    winners = [[r["pivot"], r["omit"]] for r in records if r["lo"] == low]
    intervals = [(b[0] - a[1], b[1] - a[0]) for a, b in (r["ratios"] for r in records)]
    result.update(
        {
            "cases": records,
            "top_bin": winners,
            "minimum_gap": [min(i[k] for i in intervals) for k in (0, 1)],
            "maximum_gap": [max(i[k] for i in intervals) for k in (0, 1)],
        }
    )
    return result


def run(path, digits, save, checkpoint, raw_input):
    obj = json.loads(path.read_text())
    check(
        obj.get("format")
        in ("integer-directions", "bw-direction-v1", "bw-parseval-profile-v1"),
        "input format",
    )
    if checkpoint is not None:
        print(
            "Checkpoint results are unverified until verify.py passes.", file=sys.stderr
        )
    dataset = analyze(obj["rows"], digits, checkpoint, raw_input)
    if save is None:
        print(raw(dataset).decode(), end="")
    else:
        commit(save, raw(dataset))
        print(
            "Computed",
            len(dataset["cases"]),
            "candidates, top bin",
            dataset["top_bin"],
            "score numerator",
            max(r["lo"] for r in dataset["cases"]),
            "over",
            dataset["den"],
            "gap endpoints",
            dataset["minimum_gap"],
            dataset["maximum_gap"],
            flush=True,
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("--digits", type=int, default=10)
    p.add_argument("--save", type=Path)
    p.add_argument("--checkpoint", type=Path)
    p.add_argument(
        "--raw",
        action="store_true",
        dest="raw_input",
        help="whiten the integer rows without prior row normalization",
    )
    run(**vars(p.parse_args()))
