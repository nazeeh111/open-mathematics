"""Check displayed entries, labels and plots against the finite records."""
from decimal import Decimal as D, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction as F
from pathlib import Path
import csv
import json

BASE = Path(__file__).resolve().parent


def check(test, message):
    if not test:
        raise ValueError(message)


def read_table(name):
    with (BASE/name).open() as f:
        return list(csv.DictReader(f))


def main():
    source = BASE.parent/"tilt.tex"
    if not source.exists():
        source = BASE.parent.parent/"tilt.tex"
    tex = source.read_text()
    rows = read_table("comparison.csv")
    check(len(rows)==13 and len({r["design"] for r in rows})==13,"table length")
    results = {r["design"]:r for r in rows}
    check(sum(int(r["blocks"]) for r in rows)==8281,"row block count")
    check(min(int(r["accuracy_bits"]) for r in rows)>=100,"shortfall")
    check(sum(min(F(r["gain_s_floor"]),F(r["gain_t_floor"]))>1 for r in rows)==8,
          "simultaneous strict improvements")
    for item,r in results.items():
        fields = (("all_s_ceil",ROUND_CEILING),("alt_s_floor",ROUND_FLOOR),
                  ("all_t_ceil",ROUND_CEILING),("alt_t_floor",ROUND_FLOOR))
        score = [str(D(r[k]).quantize(D("0.00000001"),rounding=direction))
                 for k,direction in fields]
        line = r"\data{"+item+"} & $"+"$ & $".join(score)+r"$ \\"
        check(tex.count(line)==1,"score panel "+item)
    r = results["random-7"]
    check(F(r["gain_s_floor"])>F("1.5405") and F(r["gain_t_floor"])>F("1.4337"),
          "dimension seven scores")
    check(F(r["alt_prob_ceil"])<F("0.000791")*F(r["prob_floor"]),"volume reversal")
    a,b = [json.loads(p.read_text()) for p in
           (BASE/"records/random-4.json", BASE.parent/"orbits/scale/random-4.json")]
    check(a["rows"]==b["rows"],"directions")
    for i,row in enumerate(a["rows"]):
        prefix = str(i)+" & "+" & ".join("$"+str(t)+"$" for t in row)+" & "
        ln = next(t for t in tex.splitlines() if t.startswith(prefix))
        vals = ln[len(prefix):].split(' ')
        for y,rec in zip((vals[0],vals[2]),(a,b),strict=True):
            w = rec["weights"]
            check(abs(F(w[i],max(w))-F(y))<=F(1,2*10**9),"rounded weight")
    tot = sum(m for _,m in a["dual"])
    for (block,count),labels,v in zip(a["dual"],["0146","0256","0345","2345"],
                                       ["0.53657","0.19435","0.09318","0.17589"],strict=True):
        check("".join(map(str,block))==labels and "$"+labels+"$" in tex,"support")
        check(abs(F(count,tot)-F(v))<=F(1,2*10**5) and "$"+v+"$" in tex,"trial probability")
    data = read_table("noise.csv")
    check(len(data)==20,"simulation count")
    graph = [v for v in data if v["design"]=="random-4"]
    check(len(graph)==4,"bars")
    for j,v in enumerate(graph):
        for shift,key,col in [(-.45,"volume_rmse","sea"),(.45,"alternative_rmse","rust")]:
            height = D(v[key])/D(v["sigma"])
            left = 2.05+2.7*j+shift
            tag = r"\fill["+col+f"] ({left-.36:.2f},0) rectangle ({left+.36:.2f},{height:.7f});"
            check(tag in tex and "{"+f"{height:.2f}"+"}" in tex,"simulation diagram")
    for record in graph[2:]:
        for key in ("difference_mse","paired_se"):
            places = 5 if record==graph[-1] else 6
            check(f'{D(record[key]):.{places}f}' in tex,"sampling errors")
    check(float(next(v for v in data if v["design"]=="random-3" and v["sigma"]=="0.05")
                ["difference_mse"])<0,"other direction")
    print("Checked 13 rows of scores, 7 sensor rows, 4 dual masses and 8 bars.")


if __name__=="__main__":
    main()
