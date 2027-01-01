"""Generate or compare the published 13-row table of exact computations."""
import argparse
from fractions import Fraction as F
from pathlib import Path
import json
import sys
import solve

HERE = Path(__file__).resolve().parent
INPUTS = HERE.parent/"orbits/unit"


def row(name,r):
    k = len(r["cycle"])
    q = F(*r["power"])
    u = F(*r["value"])
    # sqrt(V) <= kappa. The gap column is a lower bound on their ratio.
    lo,hi = solve.root(q,k)
    a,b = solve.root(u,2)
    gap,top = solve.root(q**2/u**k,2*k)
    return ",".join([name,str(k),lo,hi,a,b,gap,top])


def same(a,b):
    # Compare JSON types as well as values. Python equates True and 1.
    return json.dumps(a,sort_keys=True)==json.dumps(b,sort_keys=True)


def table(where,resume):
    out = ["array,cycle,kappa_lo,kappa_hi,opposite_lo,opposite_hi,gap_lo,gap_hi"]
    for f in sorted(INPUTS.glob("*.json")):
        target = where/f.name
        if resume and target.exists():
            r = json.loads(target.read_text())
            import audit
            audit.verify(json.loads(f.read_text()),r)
        else:
            r = solve.solve(json.loads(f.read_text()))
            if resume:
                solve.save(target,r)
            else:
                solve.need(same(json.loads(target.read_text()),r),"wrong record "+str(target))
        out.append(row(f.stem,r))
        print(out[-1],file=sys.stderr,flush=True)
    solve.need(len(out)==14,"expected 13 arrays")
    return "\n".join(out)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check",action="store_true")
    mode.add_argument("--work",type=Path,help="save one record per array, verifying existing records on resume")
    a = p.parse_args()
    s = table(a.work or HERE/"records",not a.check)
    if a.check:
        solve.need(s==(HERE/"results.csv").read_text(),"comparison table")
        print("Recomputed all optimal gains, cycles and largest opposite swaps.")
    else:
        sys.stdout.write(s)


if __name__=="__main__":
    main()
