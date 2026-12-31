"""Generate and verify the short-list comparison from original integer rows."""
import argparse
from pathlib import Path
from math import comb
import csv
import json
import sys

import compact
import verify

HERE = Path(__file__).resolve().parent
FIELDS = ["name","blocks","direct_size","direct_lower_bits",
          "fitted_size","fitted_lower_bits"]


def comparison(path, rebuild):
    src = json.loads(path.read_text())
    fit = json.loads((HERE.parent/"tilt/records"/path.name).read_text())
    n,m = len(src["rows"]),len(src["rows"][0])
    line = [path.stem,comb(n,m)]
    for mode,trial in [("direct",None),("fitted",fit)]:
        rec = compact.solve(src,trial) if rebuild else json.loads(
            (HERE/"records"/(path.stem+"-"+mode+".json")).read_text())
        result = verify.verify(src,rec)
        verify.need(result["balanced"],"published list balance")
        if rebuild:
            compact.save(rec,rebuild/(path.stem+"-"+mode+".json"))
        line += [result["distinct"],verify.show(result["saving"])]
    return line


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rebuild", type=Path, help="regenerate into a local directory")
    opt = ap.parse_args()
    if opt.rebuild:
        opt.rebuild.mkdir(exist_ok=True,parents=True)
    w = csv.writer(sys.stdout,lineterminator="\n")
    w.writerow(FIELDS)
    for p in sorted((HERE.parent/"orbits/unit").glob("*.json")):
        w.writerow(comparison(p,opt.rebuild))
        sys.stdout.flush()


if __name__=="__main__":
    main()
