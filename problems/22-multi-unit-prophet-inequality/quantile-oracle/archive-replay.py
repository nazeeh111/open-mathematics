"""Compare a full-coverage short policy against the old dual's longer law."""
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
from runpy import run_path

from coverage import check_policy


PROBLEM = Path(__file__).resolve().parents[1]
SHORT = PROBLEM / "ordered-cuts" / "finite-search"
TRANSFER = PROBLEM / "extremal/beta-potentials/horizon17/low/verify.py"


def cutoffs(record):
    n, k, unit = record["n"], record["k"], record["scale"]
    m = n - k
    matrix = record["primal"]

    def cumulative(a, b):
        if a == 0 or b == m + 1:
            return unit
        if b == 0 or a == k + 1:
            return 0
        return matrix[(a - 1) * m + b - 1]

    rows = [[Q(0)] * k for _ in range(n)]
    for a in range(k):
        for b in range(m + 1):
            selected = cumulative(a + 1, b + 1) - cumulative(a + 1, b)
            rejected = cumulative(a, b + 1) - cumulative(a + 1, b + 1) if b < m else 0
            assert min(selected, rejected) >= 0
            if selected + rejected:
                rows[a + b][k - a - 1] = Q(selected, selected + rejected)
    return rows


def main():
    cap = run_path(str(SHORT / "search.py"))["benchmark"]
    upper_bound = run_path(str(TRANSFER))["long_upper"]
    with gzip.open(SHORT / "triangle/certificates.json.gz", "rt") as src:
        records = [r for r in json.load(src) if r["n"] == 17]
    assert sorted(r["k"] for r in records) == list(range(2, 14))
    for rec in records:
        upper = upper_bound(rec, cap)
        # The rounded target leaves a strictly positive rational separation.
        scale = 10**6
        target = Q(upper.numerator * scale // upper.denominator + 1, scale)
        result = check_policy(17, rec["k"], cutoffs(rec), target)
        assert result.valid, (rec["k"], result.violating_q)
        print(f"k={rec['k']}: v18 < {target} <= v17 ({len(result.pieces)} pieces)")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    main()
