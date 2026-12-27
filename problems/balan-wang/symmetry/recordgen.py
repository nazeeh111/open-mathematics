"""Assemble and recheck a classification certificate from saved search outputs."""

import argparse
import json
from pathlib import Path

from harmonic import supports
from proof import special, verify


def generate(m, root, prior):
    candidates = list(supports(m))
    if m <= 14:
        f = prior / f"cyclic-{m}.json" if m <= 10 else root / f"dual-{m}.json"
        records = json.loads(f.read_bytes())["dual"]
        cuts = {tuple(r["modes"]): r["cuts"] for r in records}
        classes = [[list(k), cuts[k]] for k in candidates if not special(m, k)]
    else:
        classes = []
        for j, k in enumerate(candidates):
            if special(m, k):
                continue
            d = json.loads((root / f"hunt-{m}/{j:04d}.json").read_bytes())
            if d["options"]["modes"] != list(k) or "cut" not in d:
                raise ValueError(f"missing witness at m={m}, class {j}")
            classes.append([list(k), [[1, d["cut"]]]])
    data = {"m": m, "classes": classes}
    print(m, verify(m, data)[:3], flush=True)
    return data


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("m", type=int, choices=range(2, 20), nargs="+")
    p.add_argument(
        "--prior",
        type=Path,
        default=Path(__file__).resolve().parents[1] / "certificates/cyclic",
    )
    p.add_argument("--runs", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    a = p.parse_args()
    a.output.mkdir(parents=True, exist_ok=True)
    for m in a.m:
        path = a.output / f"order-{2 * m - 1:02d}.json"
        data = generate(m, a.runs, a.prior)
        if path.exists():
            if json.loads(path.read_bytes()) != data:
                raise ValueError(f"existing output differs at {path}")
        else:
            with path.open("x") as out:
                out.write(json.dumps(data, separators=(",", ":")) + "\n")
