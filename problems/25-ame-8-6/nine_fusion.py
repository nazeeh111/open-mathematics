"""Read Kitamura's phase matrices or a single pinned Pandya catalogue entry."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--catalogue", nargs=2, metavar=("JSONL","ID"))
    parser.add_argument("--toggle",nargs=2,type=int,metavar=("I","J"),
                        help="toggle a binary quadratic edge (Ising angle pi/4 up to local phases)")
    args = parser.parse_args()
    if args.catalogue:
        path, parent = args.catalogue
        raw = Path(path).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == "997c6d7cdf1beb95a0279cb61ce9dec47b9ab9a64c2b5f28ecee7eaf9f41db95"
        rows = [row for line in raw.splitlines() if (row := json.loads(line))["id"]==parent]
        assert len(rows)==1
        if args.toggle:
            i,j=args.toggle
            assert 0<=i<j<9
            rows[0]["G"][i][j] ^= 1
            rows[0]["G"][j][i] ^= 1
        for name in "GBHC":
            print(*(c for row in rows[0][name] for c in row))
    else:
        assert not args.toggle, "--toggle requires a catalogue record"
        source = Path(__file__).with_name("nine_projection.cpp").read_text()
        for name in "GBHC":
            block = source.split(f"const int {name}[9][9] = {{")[1].split("};")[0]
            entries = re.findall(r"\d+", block)
            assert len(entries) == 81
            print(*entries)


if __name__=="__main__":
    main()
