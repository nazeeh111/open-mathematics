"""Check the two finite tables, the figure and both primitive direction counts."""
import csv
from fractions import Fraction
import json
from math import comb
from pathlib import Path
import re

import audit
import bounds
import directions

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
check = audit.check


def main():
    tex = ((BASE.parent if BASE.name=="anc" else BASE)/"integral.tex").read_text(encoding="ascii")
    sets = re.findall(r"(?ms)\\begin\{table\}.*?\\midrule\n(.*?)\\bottomrule",tex)
    check(len(sets)==2,"tables")
    lower,examples = [[tuple(map(int,s.replace(" ","").split("&"))) for s in re.findall(
        r"(?m)^([0-9][0-9 &]+)\\\\$",z)] for z in sets]
    check((len(lower),len(examples))==(8,6),"row counts")
    for r,n,x,y in lower:
        v,k,w,h = bounds.best(r,n)
        check((x,y)==(v,w) and h==max(x,y),"lower bounds")
    with (HERE/"examples.csv").open() as f:
        rows = [tuple(map(int,r)) for r in list(csv.reader(f))[1:]]
    check(len(rows)==9 and all(v[:6] in [r[:6] for r in rows] for v in examples),"examples")
    count = 0
    for r,h,q,p,n,N,peak,exhaustive in rows:
        data = json.loads((HERE/"records"/f"r{r}-h{h}.json").read_text())
        check((data["base"],data["prime"],len(data["rows"]),comb(n,r))==(q,p,n,N),"dimensions")
        check(audit.verify(data)==peak and h==data["height"] and r==data["rank"],"heights")
        count += exhaustive*N
    check(count==333412 and str(count) in tex,"coverage")
    first = json.loads((HERE/"records/r3-h101.json").read_text())
    shown = re.findall(r"[0-9.]+/(-?\d+)/(-?\d+)/(-?\d+)/([1-8])(?=,|\})",tex)
    check(len(shown)==8 and all(list(map(int,v[:3]))==first["rows"][i] and
          int(v[3])==i+1 for i,v in enumerate(shown)),"first figure")
    check(audit.verify(first,True)==7574 and "7574/101^2" in tex,"example")
    states,stats = directions.verify()
    check(str(states) in tex and str(stats[0])+" intervals" in tex,"primitive checks")
    # Powers for C_2,C_3,C_4 and the auxiliary rank-five bound.
    pi = Fraction(22,7)
    for r,ratio in [(2,Fraction(2)),(3,32/(3*pi)),(4,Fraction(6))]:
        power = (Fraction(4*(r-1),r))**r*Fraction(r+2,2)**2/ratio
        check(power<Fraction(10,3)**r,"small-rank constants")
    check(Fraction(8,5)**10*10*Fraction(7,2)**4<Fraction(10,3)**10,"rank five")
    print("Checked two finite tables, 333412 enumerated blocks in the ledger,",
          "the eight-column figure, direction counts and constants.")


if __name__=="__main__":
    main()
