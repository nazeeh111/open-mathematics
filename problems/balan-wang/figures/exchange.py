"""Draw the fixed-sensor comparison for the saved Random 7 input."""
from fractions import Fraction
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0,str(BASE/"opposite"))
import check_middle
import middle


def compare():
    x = json.loads((BASE/"orbits/unit/random-7.json").read_text())
    rec = middle.search(x,0)
    W,T = check_middle.verify(x,rec)
    i,j,s,t = rec["edge"]
    if not (i==0 and j==1 and Fraction("4676362.52")<W<Fraction("4676362.53")
            and 2162**2<W and len(set(s)&set(t))==3):
        raise ValueError("changed witness")
    return i,j,s,t


def draw():
    i,j,s,t = compare()
    paper = "#fafaf7"
    ink,green,orange,pale,subtle = "#132f46","#00645d","#a23f1a","#e4eaeb","#4c6374"
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1080" height="491" viewBox="0 0 1080 491" role="img" aria-labelledby="a b">',
           '<title id="a">Swap two sensors in a pair of seven-row blocks</title>',
           '<desc id="b">Switch rows 1 and 2 between two blocks. Every row occurs just as often. The volume product grows by more than 4,676,362 times and no positive gain changes the factor.</desc>',
           f'<rect width="1080" height="491" fill="{paper}"/>',
           '<g font-family="Helvetica Neue,Arial,sans-serif">']
    def txt(x,y,s,k=24,fg=ink,bold=False,anchor="start"):
        out.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{k}" fill="{fg}" font-weight="{700 if bold else 400}">{s}</text>')
    txt(40,56,"Trade sensors 1 and 2",37,ink,True)
    txt(1040,54,"13 sensors  /  dimension 7",24,subtle,False,"end")
    for k in range(13):
        txt(198+65*k,117,k+1,22,orange if k in (i,j) else subtle,k<2,"middle")
    for lab,z,a,b in [("Before",135,i,j),("After",265,j,i)]:
        txt(40,z+60,lab,25,ink,True)
        for row,(mark,others) in enumerate(((a,s),(b,t))):
            y=z+51*row
            for k in range(13):
                x=198+65*k
                fill=orange if k==mark else green if k in others else pale
                out.append(f'<rect x="{x-27}" y="{y}" width="54" height="40" rx="4" fill="{fill}"/>')
                if k==mark:
                    txt(x,y+28,str(k+1),23,"#ffffff",True,"middle")
                if k in others:
                    out.append(f'<circle cx="{x}" cy="{y+20}" r="5" fill="{paper}"/>')
    out.extend(['<path d="M40 245H1040 M40 380H1040" stroke="#b9cace" stroke-width="1"/>'])
    txt(40,425,"Volume product",22,subtle)
    txt(257,429,"× 4,676,362.52…",32,green,True)
    txt(40,464,"Any choice of positive gains gives the same factor.",23,ink)
    txt(1040,429,"Fixed example",21,subtle,False,"end")
    txt(1040,464,"Random 7",24,ink,True,"end")
    out.extend(["</g>","</svg>",""])
    return "\n".join(out)


if __name__=="__main__":
    if sys.argv[1:]==["--check"]:
        if draw()!=(HERE/"exchange.svg").read_text():
            raise ValueError("illustration")
        print("Verified the illustrated fixed-label exchange and its volume ratio.")
    elif len(sys.argv)==1:
        print(draw(),end="")
    else:
        raise SystemExit("use --check or no arguments")
