"""Link all displayed tables to rational bounds and to the separate simulation log."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from math import isfinite
import csv
import json
import re

import cell
import audit
import compare
import decode
import enclosure
import saturate
import first
import saturation_audit as sat

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
check = cell.need


def interval(rec):
    d = 10**rec["digits"]
    return F(rec["lower"],d),F(rec["upper"],d)


def floor_check(s,x,y):
    v = F(s)
    check(re.fullmatch(r"\d+\.\d{4}",s) and v<=x<=y<v+F(1,10000),"published floor "+s)


def gram_check(raw):
    # Sylvester's criterion via determinant expansion, independent of
    # compare.strict_energy's elimination pivots.
    power = F(1793,10000)**2
    counter = 0
    for b in combinations(raw,4):
        gram = [[sum(F(u[i]*u[j],cell.norm(u)) for u in b)-power*(i==j)
                 for i in range(4)] for j in range(4)]
        for d in range(1,5):
            check(sat.det([v[:d] for v in gram[:d]])>0,"fitted stability")
            counter += 1
    check(counter==140,"pivot count")


def main():
    p = (BASE.parent if BASE.name=="anc" else BASE)/"quantized.tex"
    text = p.read_text(encoding="ascii")
    t = text.replace("{,}","")
    printed = re.findall(r"(?m)^((?:Free|Random|Fitted|Paley|Fourier) [47])\s*&([^\n]+)\\\\$",text)
    expected = {"free-4","free-7","random-4","random-7","fitted-4","paley-7","fourier-4","fourier-7"}
    for label,line in printed:
        name = label.lower().replace(" ","-")
        expected.remove(name)
        if name=="fitted-4":
            path,record = HERE/"fitted.json",HERE/"fitted-result.json"
        else:
            path,record = BASE/"orbits/unit"/(name+".json"),HERE/"records"/(name+".json")
        data,z = cell.read(path),cell.read(record)
        audit.both(data,z)
        n,a,b,c,d = [x.strip() for x in line.split("&")]
        r = z["one"]
        check(int(n)==r["threshold"],"table threshold")
        check(F(a)**2<=1/F(*r["h2"])<(F(a)+F(1,10000))**2,"table height")
        floor_check(b,*interval(z["box"]))
        sets = {v["L"]:v for v in r["distances"]}
        for L,s in [(15,c),(255,d)]:
            floor_check(s,*interval(sets[L]))
        if name=="fitted-4":
            gram_check(data["rows"])
            for x in interval(z["box"]):
                v = format(float(x),".9f")
                check(v in text and x==F(v),"fitted interval")
    check(not expected and len(printed)==8,"table rows")

    # The first equality is determined by the last failure and the
    # first success because the scaled feasible sets are nested in L.
    metric_table = re.findall(
        r"(?m)^\s*\(([0-9/]+),([0-9/]+)\)&(.+?)\s*&([0-9/]+)&(\d+)\\\\",text)
    check(len(metric_table)==2,"printed metric table")
    for name,(c0,c1,matrix,hs,Ls) in zip(("boundary","resonant"),metric_table,strict=True):
        d = cell.read(HERE/(name+".json"))
        a,g = saturate.model(d)
        check(a[0]==(1,0) and a[1]==(0,1) and a[2]==(F(c0),F(c1)),"printed row")
        k = re.fullmatch(r"(?:\\frac\{(\d+)\}\{(\d+)\})?\\left\(\\begin\{smallmatrix\}"
                         r"(\d+)&(\d+)\\\\(\d+)&(\d+)\\end\{smallmatrix\}\\right\)",matrix)
        check(k is not None,"metric format")
        mul = F(int(k[1]),int(k[2])) if k[1] else F(1)
        check(g==tuple(tuple(mul*int(k[3+2*i+j]) for j in range(2)) for i in range(2)),
              "printed metric")
        L,h = int(Ls),F(hs)
        check(first.first(d)["first"]==L,"first precision by reversed ties")
        for depth in [L-1,L,L+1]:
            r = saturate.result(d,depth)
            sat.verify(d,r)
            check(F(*r["H_squared"])==h and r["saturated"]==(depth>=L),"equality threshold")
        if name=="boundary":
            check(sat.verify(d,saturate.result(d,4))==(1,0),"closed only")
    d = cell.read(HERE/"sample.json")
    r = decode.run(d)
    check(enclosure.verify(d,r)==F(169,45000) and r["signal"]==[[2,5],[-4,15]],"ball")
    check(all(x in t for x in ["1825052","4116981","1.363101","1.363102","0.6815505"]),
          "large marginal example")
    compare.ratio_bounds()
    # Reconstruct the opening example exactly in grid units.
    examples = [[F(i,10),F(5,14)] for i in (-1,1)]
    for x in examples:
        v = [7*abs(cell.dot(x,y))/5 for y in [[5,0],[0,5],[3,4]]]
        check([int(q+F(1,2)) for q in v]==[1,3,2] and v[1]==F(5,2),"opening example")
    print("All 32 printed floors, 8 thresholds, 140 Gram minors, 2 finite equality examples and the decoder passed.")

    # Only compare rounded simulation summaries here. trial_check.py
    # separately regenerates all signals, noise and estimates.
    with (HERE/"noise.csv").open() as stream:
        log = list(csv.DictReader(stream))
    lines = re.findall(r"(?m)^(4|8|12)\s*&([^\n]+)\\\\$",text)
    check(len(lines)==len(log)==6,"simulation rows")
    for (bits,tail),row in zip(lines,log,strict=True):
        noise,*values = [x.strip() for x in tail.split("&")]
        check(row["trials"]=="16384" and row["bits"]==bits and F(noise)==F(row["budget_steps"]),
              "simulation case")
        for actual,field in zip(values,["old_rmse","fit_rmse","old_p95","fit_p95"],strict=True):
            q = float(row[field])
            check(isfinite(q) and actual==format(q,".6f"),"simulation entry "+actual)
    print("24 simulation values agree with the rounded log. This comparison is numerical.")


if __name__=="__main__":
    main()
