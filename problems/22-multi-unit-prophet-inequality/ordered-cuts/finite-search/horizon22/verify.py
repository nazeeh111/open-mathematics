"""Replay exact lower bounds at 22 draws and upper bounds at 23 draws."""
import gzip
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
ARCHIVE = HERE / "certificates.json.gz"
CAPACITIES = range(2, 18)
transfer = run_path(str(HERE.parent / "horizon21" / "verify.py"))
search = transfer["search"]
gap = transfer["gap"]


def main():
    if not __debug__:
        raise SystemExit("Run without -O.")
    with gzip.open(ARCHIVE, "rt") as stream:
        records = json.load(stream)
    assert [r["k"] for r in records] == list(CAPACITIES)
    for record in records:
        assert record["n"] == 22
        bound = gap(record)
        assert bound > 0, record["k"]
        print(record["k"], search["decimal_outward"](bound, 12), flush=True)


if __name__ == "__main__":
    main()
