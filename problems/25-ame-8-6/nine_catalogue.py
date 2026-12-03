"""Convert the pinned Pandya phase catalogue into input for nine_catalogue.cpp."""
import hashlib
import json
import sys
from pathlib import Path

def main():
    raw = Path(sys.argv[1]).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "997c6d7cdf1beb95a0279cb61ce9dec47b9ab9a64c2b5f28ecee7eaf9f41db95"
    rows = [json.loads(line) for line in raw.splitlines()]
    assert len({row["id"] for row in rows}) == len(rows) == 213
    for row in rows:
        assert row["N"] == 9 and row["d"] == 6
        matrices = [row[key] for key in ("G", "B", "H", "C")]
        assert all(len(m) == 9 and all(len(v) == 9 for v in m) for m in matrices)
        print(row["id"], *(c for m in matrices for v in m for c in v))

if __name__ == "__main__":
    main()
