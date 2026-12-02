"""Replay a half-integral decision gap with a shared middle-row strip order."""

import argparse
from base64 import b85decode
from collections import defaultdict
from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

from asymmetric_capped import OrderCNF
from closure import close, maekawa, problem
from longitudinal_code import valid_order
from signed_lp import dimensions, verify_witness


HERE = Path(__file__).resolve().parent
CERTIFICATE = HERE / "signed_strip_gap.json"


def check_strip(width, order, offset, arcs):
    span = range(offset, offset + 2 * width)
    assert sorted(order) == list(span)
    local_arcs = [
        (a - offset, b - offset, page)
        for a, b, page in arcs
        if a in span and b in span
    ]
    assert valid_order(tuple(cell - offset for cell in order), local_arcs)
    middle = range(width, 2 * width)
    return tuple(cell for cell in order if cell in middle)


def verify_order_cut(width, arcs, pairs, weights):
    """Minimize a weighted sum of signed crossings on the closure's extensions."""
    reach = close(width, arcs, pairs)
    assert reach is not None
    cells = range(3 * width)
    prior = [sum(1 << u for u in cells if (reach[u] >> v) & 1) for v in cells]
    # Appending v contributes x_uv = 1 for exactly the u already in the prefix.
    terms = [defaultdict(int) for _ in cells]
    for pair_id, weight in weights.items():
        a, b, c, d = pairs[int(pair_id)]
        terms[c][a] += weight
        terms[c][b] -= weight
        terms[d][a] -= weight
        terms[d][b] += weight
    changes = [[(1 << u, w) for u, w in row.items() if w] for row in terms]
    full = (1 << len(cells)) - 1

    @cache
    def minimum(prefix):
        if prefix == full:
            return 0
        return min(
            sum(w for mask, w in changes[v] if mask & prefix) + minimum(prefix | (1 << v))
            for v in cells if not (prefix >> v) & 1 and not prior[v] & ~prefix
        )

    assert minimum(0) == 1 and minimum.cache_info().currsize == 9483
    print("Verified a signed sum of at least one on every extension of the closure.")


def verify(data, checker=None):
    labels = data["labels"]
    width = dimensions(labels)
    assert width == 13 and maekawa(width, labels)
    arcs, pairs = problem(width, labels)

    rows = data["twice_upper_triangle"]
    assert [len(row) for row in rows] == list(range(3 * width - 1, 0, -1))
    digits = "".join(rows)
    assert set(digits) == {"0", "1", "2"} and digits.count("1") == 333
    verify_witness(labels, (Fraction(int(value), 2) for value in digits))

    upper_middle = check_strip(width, data["upper_strip"], 0, arcs)
    lower_middle = check_strip(width, data["lower_strip"], width, arcs)
    assert upper_middle == lower_middle
    print("Verified exact half-integral comparisons and two folds with the same middle order.")

    verify_order_cut(width, arcs, pairs, data["pair_weights"])

    if checker:
        scratch = HERE / "lean" / ".build"
        scratch.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=scratch) as directory:
            cnf = Path(directory) / "signed-strip-gap.cnf"
            lrat = Path(directory) / "signed-strip-gap.lrat"
            OrderCNF(width, arcs).write(cnf, [])
            lrat.write_bytes(gzip.decompress(b85decode("".join(data["lrat_gzip_b85"]))))
            subprocess.run([checker, str(cnf), str(lrat)], check=True)
    else:
        print("Pass --lrat-checker to check the stored full-grid unfolding proof.")


def main():
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lrat-checker", help="independent checker accepting CNF and LRAT paths")
    args = parser.parse_args()
    verify(json.loads(CERTIFICATE.read_text()), args.lrat_checker)


if __name__ == "__main__":
    main()
