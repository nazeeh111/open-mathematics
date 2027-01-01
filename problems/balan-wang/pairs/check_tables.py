"""Check the figures and table in the actual source, and the advertised fractions."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
import csv
import hashlib
import json
import re
import slots
from certificate import need,verify
import signals

HERE = Path(__file__).resolve().parent


def read(name):
    return json.loads(name.read_text())


def main():
    source = HERE.parent/"pairs.tex"
    if not source.exists():
        source = HERE.parent.parent/"pairs.tex"
    text = source.read_text(encoding="ascii")
    print("Manuscript SHA256",hashlib.sha256(source.read_bytes()).hexdigest(),flush=True)
    info = read(HERE/"records/mod-24-23-volume.json")
    a = read(HERE.parent/"dispersion/large/mod-24.json")
    answer = verify(a,info)
    shared = info["shared"]+1
    need(shared==24,"common label in Figure 1")
    for label in ("first","second"):
        values = ",".join(str(x+1) for x in answer[label] if x+1!=shared)
        need(text.count(r"\foreach \i in {"+values+"}")==1,"Figure 1 selections")
    for tag in (r"\foreach \y in {1.14,1.69}",r"(.80+.253*24,\y)",r"16\,123\,801\,841\,550"):
        need(tag in text,"Figure 1 reference")
    need(comb(47,24)==16123801841550 and answer["volume4"]*79000**4<1,"volume bound")
    need(comb(46,23)//2==4116715363800 and r"4\,116\,715\,363\,800" in text,"partition count")
    rec = read(HERE/"records/mod-24-1-omega.json")
    need(rec["shared"]==1 and rec["exchange"]==[41,16],"row swap")
    need(verify(a,rec)["omega2"]*29500**2<1,"projective bound")
    y = read(HERE/"witness/mod-24-1-omega.json")
    value,labels = signals.check(a,{},y)
    need(labels==[16] and value*5700000**2<1,"witness score and label")
    need(all(v in text for v in [r"1/79\,000",r"1/29\,500",r"1/5\,700\,000",
                     "sensors 42 and 17","only at sensor 17"]),"paper thresholds")
    small = read(HERE.parent/"orbits/unit/random-3.json")
    cert = read(HERE/"records/random-3-0-exact.json")
    need(verify(small,cert)["trial4"]>F("1.0045")**4 and "1.0045" in text,
         "small exceptional case")
    # The slot figure uses zero-based positions, with the later
    # endpoint excluded from each half-open group.
    plan = slots.plan(1021,401)
    counts = Counter(v for v,_ in plan["slots"])
    start,parts = 0,[]
    for i,(mass,count) in enumerate(sorted(counts.items()),1):
        parts.append(f"{start}/{count}/{mass}/{i}")
        start += count
    need(start==99 and ",".join(parts) in text,"slot-count figure")
    i,j = sorted(plan["distinguished"])
    need(not set(plan["slots"][i][1]) & set(plan["slots"][j][1]),"disjoint slots")
    need((r"\foreach \x in {"+f"{i},{j}"+"}") in text,"highlighted slots")
    # Recover each of the seven printed rows from the measurement file.
    with (HERE/"results.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    numeric = [line.split("&") for line in text.splitlines() if re.match(r"^(16|20|24) &",line)]
    need(len(numeric)==7 and len(rows)==23,"coverage")
    compared = set()
    for row in numeric:
        m,f,selection,n,g,h,r = [x.strip().removesuffix(r"\\") for x in row]
        modes = {"Volume":["volume"],"Exchange":["omega"],"Both":["volume","omega"]}[selection]
        for mode in modes:
            matches = [d for d in rows if d["array"]=="mod-"+m and
                       int(d["shared"])==int(f)-1 and d["search"]==mode]
            need(len(matches)==1,"row index")
            d = matches[0]
            need([n,g,h,r]==[d[t] for t in ("starts","geomean_upper",
                                            "exchange_upper","unit_signal_upper")],"table entry")
            compared.add((m,f,mode))
    need(len(compared)==10,"all ten larger cases represented")
    print("Verified the 47-row selection, 99 slots, 10 results in 7 rows and three strict bounds.")


if __name__=="__main__":
    main()
