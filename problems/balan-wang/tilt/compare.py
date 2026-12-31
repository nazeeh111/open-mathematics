"""Rebuild the comparison between protecting volume and protecting signals.

For each pair of gains, verify both Parseval scores by an exhaustive
definiteness test. The comparator is a fixed feasible alternative and the
denominators in the last two columns bound *all* optimal-volume designs.
All lower endpoints round down and all upper endpoints round up.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb
import argparse
import csv
import json
import sys

from check import array, bracket, decimal, inclusions, masses, need, root, verify

BASE = Path(__file__).resolve().parent
FIELDS = ("design","blocks","dual_size","prob_floor","prob_ceil","accuracy_bits",
          "s_floor","s_ceil","all_s_ceil","all_t_ceil","alt_prob_ceil",
          "alt_s_floor","alt_s_ceil","alt_t_floor","gain_s_floor","gain_t_floor")


def read(path):
    return json.loads(path.read_text())


def compare(f):
    cert = read(f)
    orig = read(BASE.parent/"orbits/unit"/f.name)
    alt = read(BASE.parent/"orbits/scale"/f.name)
    r = verify(cert,orig,12)
    n,m = array(orig["rows"])
    a = orig["rows"]
    array(alt["rows"])
    need(a==alt["rows"],"alternate directions")
    w = alt["weights"]
    z = masses(a,w)
    lo,hi,_ = bracket(a,w,min(z,key=z.get),12)
    t = lo/root(max(inclusions(n,z.items())),16,True)
    # The exponent is a conservative number of certified bits, capped at 120.
    gap = 1-r["minimum"]/r["upper"]
    bits = max(i for i in range(121) if gap*(1<<i)<=1)
    return [f.stem,comb(n,m),len(cert["dual"]),decimal(r["minimum"],22),
            decimal(r["upper"],22,True),bits,decimal(r["lo"],12),
            decimal(r["hi"],12,True),decimal(r["all_parseval"],12,True),
            decimal(r["all_cap"],12,True),
            decimal(F(min(z.values()),sum(z.values())),22,True),
            decimal(lo,12),decimal(hi,12,True),decimal(t,12),
            decimal(lo/r["all_parseval"],10),decimal(t/r["all_cap"],10)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("names", nargs="*",help="record stems, default all")
    opt = ap.parse_args()
    records = BASE/"records"
    paths = ([records/(name+".json") for name in opt.names] if opt.names else
             sorted(records.glob("*.json")))
    writer = csv.writer(sys.stdout,lineterminator="\n")
    writer.writerow(FIELDS)
    for f in paths:
        writer.writerow(compare(f))
        sys.stdout.flush()


if __name__=="__main__":
    main()
