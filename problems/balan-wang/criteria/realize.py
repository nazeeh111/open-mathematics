"""Evaluate a seven-by-four optimizer approximately. Use check.py for exact claims."""

import argparse
import json

import check
import numpy as np
import systems


def realize(kind):
    source = "trace" if kind == "trace-k" else kind
    record = check.read(check.ROOT, source, 6)
    t, _ = check.check(record, source)
    bases = [check.BASES[i] for i in record["blocks"]]
    rows, *_ = systems.unpack(
        source, bases, [v / check.SCALE for v in record["center"]]
    )
    x = np.asarray(rows)
    s = (t.lo + t.hi) / (2 * check.SCALE)
    if kind in ("clipped", "trace-k"):
        # See the two transformations of the column metric in Section 2.
        c = np.eye(4) - 0.75 * s * s * np.linalg.inv(x.T @ x)
        x = x @ np.linalg.cholesky(c)
        if kind == "trace-k":
            x *= np.sqrt(7 / (7 - 3 * s * s))
    return x


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kind", choices=(*systems.FIELDS, "trace-k"))
    args = parser.parse_args()
    print(
        json.dumps(
            {"objective": args.kind, "matrix": realize(args.kind).tolist()},
            allow_nan=False,
        )
    )
