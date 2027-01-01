"""Check published floors by exact powers, then audit each restricted list's bounds."""
from fractions import Fraction as F
import json
from pathlib import Path
import re

from audit import check, verify as audit
import check_middle
import check_panel
import middle
import panel


HERE = Path(__file__).resolve().parent
BASE = HERE.parent


def read(name):
    return json.loads(name.read_text())


def floor_check(x,d,s):
    t = F(s)
    check(re.fullmatch(r'\d+\.\d{3}',s) and t**d<=x<(t+F(1,1000))**d,"incorrect table floor "+s)


def main():
    source = (BASE.parent if BASE.name=="anc" else BASE)/"opposite.tex"
    text = source.read_text(encoding="ascii")
    table = {}
    for label,vals in re.findall(r'(?m)^(Fourier \d|Free \d|Random \d|Paley \d) & (.*?)\\\\$',text):
        name = label.lower().replace(" ","-")
        check(name not in table,"repeated array")
        table[name] = vals.split(" & ")
    check(len(table)==7,"printed rows")
    check(middle.benchmark()==(HERE/"middle.csv").read_text(),"middle data")
    check(panel.benchmark()==(HERE/"panel.csv").read_text(),"list data")
    hits = count = 0
    sources = sorted((BASE/"orbits/unit").glob("*.json"))
    check(len(sources)==13 and set(table)<={x.stem for x in sources},"input set")
    for path in sources:
        x = read(path)
        cert = read(HERE/"records"/path.name)
        q,d,v,_ = audit(x,cert)
        hits += int(q**2==v**d)
        unrestricted = middle.search(x)
        prescribed = middle.search(x,0)
        w,_ = check_middle.verify(x,unrestricted)
        wa,_ = check_middle.verify(x,prescribed)
        for g,exponent in [(2,20),(3,12)]:
            f,h,sq = check_panel.verify(x,panel.search(x,groups_count=g),exponent)
            check(1<=f<=wa<=w and w**d<=q**2 and q**2<=sq**d,"bracket")
            if path.stem=="random-7":
                check(F("214.194")**2<f<F("214.195")**2 and
                      "214.194" in text and "214.195" in text,"short list floor")
                if g==2:
                    check(sq<F("11428.148")**2 and "11428.148" in text and
                          (1+42*sq)*F("0.0000135")**2<1 and "0.0000135" in text,
                          "post-scaling guarantee")
            count += 1
        if path.stem in table:
            a,b,c,e,l = table[path.stem]
            for u,r,s in [(wa,2,a),(w,2,b),(v,2,c),(q,d,e)]:
                floor_check(u,r,s)
            check(str(d)==l,"cycle length")
        if path.stem=="random-7":
            check(d==2 and F("9.450273186")**2<q/v<F("9.450273187")**2 and
                  "9.450273186" in text and "9.450273187" in text,"last row")
    check(hits==6 and count==26,"equality and list counts")
    check(panel.describe(7,0)==(1716,3792,3830,554400) and
          panel.describe(7,0,3)==(1716,5124,5151,554400),"list counts")
    for s in ("3830","5151","554400"):
        check(s in text.replace("{,}","").replace(",",""),"published count "+s)
    print("Checked 28 printed floors, cycle lengths, 6 equalities and 26 fixed-list bounds.")


if __name__=="__main__":
    main()
