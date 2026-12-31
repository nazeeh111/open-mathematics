"""Check the reported numbers, the seven sets in Figure 1 and the paired graph."""
from fractions import Fraction as F
import hashlib
from pathlib import Path
from math import comb
import csv
import json
import re

from verify import need,show,verify


HERE = Path(__file__).resolve().parent


def main():
    path = HERE.parent/"dispersion.tex"
    if not path.exists():
        path = HERE.parent.parent/"dispersion.tex"
    raw = path.read_bytes()
    tex = raw.decode("ascii")
    print("Manuscript SHA256",hashlib.sha256(raw).hexdigest(),flush=True)
    with (HERE/"bounds.csv").open() as f:
        rows = sorted(csv.DictReader(f),key=lambda row:(int(row["name"][-1]),row["name"]))
    need(len(rows)==13 and len(set(r["name"] for r in rows))==13,"thirteen arrays")
    blocks,contacts = 0,0
    pairs = []
    for i,v in enumerate(rows):
        key = v["name"]
        src = json.loads((HERE.parent/"orbits/unit"/(key+".json")).read_text())
        data = src["rows"]
        m,n = len(data[0]),len(data)
        need(m==int(key[-1]) and n==2*m-1 and comb(n,m)==int(v["blocks"]),"case")
        blocks += int(v["blocks"])
        y = 126-10*i
        line = [f"{y//10}.{y%10}".lstrip("0"),key]
        a = []
        for mode in ("direct","fitted"):
            cert = json.loads((HERE/"records"/(key+"-"+mode+".json")).read_text())
            value = verify(src,cert)
            need(value["distinct"]==value["contacts"]==int(v[mode+"_size"]),"size")
            need(value["balanced"] and value["fields"]==1,"single cancellation")
            contacts += value["contacts"]
            bits = value["saving"]
            need(show(bits)==v[mode+"_lower_bits"],"CSV bound")
            line.append(show(bits,2))
            a.append(bits)
        need(0<a[0]<a[1],"positive improvement")
        pairs.append("/".join(line))
        if key=="random-4":
            # 2^(-7.20/2)<0.083 by taking fifth powers.
            need(a[1]>F("7.20") and F(1,2**18)<F("0.083")**5,"seven")
            dots = [f"{j}/{h}" for j,r in enumerate(cert["contacts"]) for h in r["block"]]
            need(len(dots)==28 and tex.count(",".join(dots))==1,"figure 1 labels")
        if key=="random-7":
            need(a[1]>22 and len(cert["contacts"])==13,"thirteen")
    need(contacts==247 and blocks==8281,"audit totals")
    pat = r"\\foreach \\r/\\name/\\a/\\b in \{\s*([^}]+)\}"
    data = re.findall(pat,tex)
    need(len(data)==1 and data[0].strip()==",\n".join(pairs),"paired figure")
    for m,p in [(16,31),(20,41),(24,53)]:
        src = json.loads((HERE/"large"/f"mod-{m}.json").read_text())
        rec = json.loads((HERE/"large"/f"list-{m}.json").read_text())
        x = verify(src,rec)
        n = 2*m-1
        count = "$"+f"{comb(n,m):,}".replace(",",r"\,")+"$"
        parts = [m,n,p,count,x["distinct"],show(x["saving"],3)]
        need(tex.count(" & ".join(map(str,parts))+r"\\")==1,"large table")
    need(x["saving"]>24 and x["distinct"]==47,"last claim")
    print("Verified both data figures, 26 lists, 3 modular examples and the displayed bounds.")


if __name__=="__main__":
    main()
