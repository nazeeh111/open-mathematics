"""Deterministic examples and resumable determinant enumeration."""
import argparse
import json
from math import comb
from pathlib import Path

import audit
import construct

HERE = Path(__file__).resolve().parent
CASES = [(3,72,6,7),(3,101,4,7),(3,1000,14,23),(4,2048,9,13),
         (4,100003,30,41),(5,1000000,23,29),(3,1000000,None,None),
         (4,10**9,None,None),(6,10**16+2027,None,None)]


def run(work=None):
    lines = ["rank,height,base,prime,rows,blocks,peak_squared_numerator,enumerated"]
    for r,h,q,p in CASES:
        if q is None:
            q,p = construct.parameters(r,h)
        target = HERE/"records"/f"r{r}-h{h}.json"
        output = work/target.name if work else None
        if output and output.exists():
            record = json.loads(output.read_text())
        else:
            record = construct.attempt(r,h,q,p)
        audit.check((r,h,q,p)==tuple(record[k] for k in ("rank","height","base","prime")),
                    "record identity")
        exhaustive = comb(p+1,r)<=200000
        peak = audit.verify(record,exhaustive)
        if work:
            construct.save(output,record)
        else:
            audit.check(repr(json.loads(target.read_text()))==repr(record),"stored record")
        lines.append(",".join(map(str,[r,h,q,p,p+1,comb(p+1,r),peak,int(exhaustive)])))
    return "\n".join(lines)+"\n"


if __name__=="__main__":
    a = argparse.ArgumentParser(description=__doc__)
    m = a.add_mutually_exclusive_group(required=True)
    m.add_argument("--work",type=Path,help="directory of records. Reuse to resume after an interruption")
    m.add_argument("--check",action="store_true")
    args = a.parse_args()
    csv = run(args.work)
    if args.check:
        audit.check(csv==(HERE/"examples.csv").read_text(),"example table")
        print("Verified",len(CASES),"constructions at their exact maximum determinants.")
    else:
        print(csv,end="")
