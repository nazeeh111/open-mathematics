"""Regenerate 13 comparisons. Reuse a results directory to resume between inputs."""
import argparse
from pathlib import Path
import sys
import cell
import box
from fractions import Fraction as F

HERE = Path(__file__).resolve().parent
LEVELS = [15,255,4095]


def table(name,x,y):
    def display(num):
        return f"{num//10**9}.{num%10**9:09d}"
    cell.need(y["digits"]==9 and all(p["digits"]==9 for p in x["distances"]),"digits")
    cell.need([p["L"] for p in x["distances"]]==LEVELS,"grids")
    m = F(*x["h2"])
    a = cell.floor_root(10**18/m)
    b = cell.ceil_root(10**18/m)
    return ",".join([name,str(x["threshold"]),display(a),display(b),display(y["lower"]),
                     display(y["upper"])]+[display(p[s]) for p in x["distances"]
                                            for s in ("lower","upper")])


def run(work):
    data = ["array,L0,inv_h_lo,inv_h_hi,H_lo,H_hi,"+
            ",".join(f"L{k}_lo,L{k}_hi" for k in LEVELS)]
    dest = work or HERE/"records"
    for file in sorted((HERE.parent/"orbits/unit").glob("*.json")):
        source = cell.read(file)
        target = dest/file.name
        if work and target.exists():
            import audit
            record = cell.read(target)
            audit.both(source,record)
        else:
            record = {"one":cell.solve(source,LEVELS),"box":box.solve(source)}
            if work:
                cell.save(record,target)
            else:
                cell.need(repr(record)==repr(cell.read(target)),"changed output "+file.name)
        data.append(table(file.stem,record["one"],record["box"]))
        print(data[-1],file=sys.stderr,flush=True)
    cell.need(len(data)==14,"13 inputs")
    return "\n".join(data)+"\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--check",action="store_true")
    g.add_argument("--work",type=Path)
    r = p.parse_args()
    tab = run(r.work)
    if r.work:
        sys.stdout.write(tab)
    else:
        cell.need(tab==(HERE/"results.csv").read_text(),"published table")
        print("Recomputed the 13 interval counts, 13 limit intervals and 39 finite comparisons.")


if __name__=="__main__":
    main()
