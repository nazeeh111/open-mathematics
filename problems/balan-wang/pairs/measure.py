"""Compute exact bounds from the published pair records and optional replays."""
from pathlib import Path
from math import comb,isqrt
import argparse
import csv
import json
import sys

from certificate import need,verify,upper
from signals import construct,check
from find import generate
from compact import save

HERE = Path(__file__).resolve().parent
FIELDS = ["array","shared","search","starts","partitions","geomean_lower","geomean_upper",
          "exchange_upper","unit_signal_upper"]


def cases():
    for path in sorted((HERE.parent/"orbits/unit").glob("*.json")):
        yield path,0,"exact",1
    for m,label,count in [(16,0,128),(20,0,128),(24,0,128),(24,1,64),(24,23,64)]:
        for mode in ("volume","omega"):
            yield HERE.parent/"dispersion/large"/f"mod-{m}.json",label,mode,count


def floor4(x):
    scale = 10**12
    v = isqrt(isqrt(x.numerator*scale**4//x.denominator))
    return f"{v//scale}.{v%scale:012d}"


def row(path,shared,mode,starts,dest):
    a = json.loads(path.read_text())
    n = len(a["rows"])
    ref = f"{path.stem}-{shared}-{mode}.json"
    rec = json.loads((HERE/"records"/ref).read_text())
    need(rec["shared"]==shared,"shared label")
    if dest:
        w = [v for i,v in enumerate(rec["weights"]) if i!=shared]
        got = generate(a,shared,starts=starts,exact=mode=="exact",
                       work=dest/"progress"/f"{path.stem}-{shared}",
                       objective="omega" if mode=="omega" else "volume",trial_weights=w)
        need(got==rec,"replay mismatch")
        save(got,dest/ref)
    result = verify(a,rec)
    pair = construct(a,{},rec)
    need(pair==json.loads((HERE/"witness"/ref).read_text()),"signal record")
    value,_ = check(a,{},pair)
    if dest:
        (dest/"witness").mkdir(exist_ok=True)
        save(pair,dest/"witness"/ref)
    return [path.stem,shared,mode,starts,comb(n-1,(n-1)//2)//2,
            floor4(result["trial4"]),upper(result["volume4"],4,12),
            upper(result["omega2"],2,12),upper(value,2,12)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rebuild",type=Path,help="regenerate the lists at the saved trial weights")
    ap.add_argument("--array",help="process one named array")
    args = ap.parse_args()
    if args.rebuild:
        args.rebuild.mkdir(parents=True,exist_ok=True)
    tasks = [t for t in cases() if not args.array or t[0].stem==args.array]
    need(tasks,"unknown array")
    out = csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(FIELDS)
    for t in tasks:
        out.writerow(row(*t,args.rebuild))
        sys.stdout.flush()


if __name__=="__main__":
    main()
