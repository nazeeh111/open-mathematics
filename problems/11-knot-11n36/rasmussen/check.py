"""Rational Rasmussen test on each fixed PD chosen in bands/candidates."""
from pathlib import Path
import json
from khoca import InteractiveCalculator
from spherogram import Link


def rasmussen(calc, pd):
    data = calc(pd)[1]
    grades = sorted(q for h,q,tors,mult in data if h==0 and tors==0 and mult==1)
    assert len(data)==2 and len(grades)==2 and grades[1]-grades[0]==2
    return sum(grades)//2


if __name__=="__main__":
    calc=InteractiveCalculator(1,(-1,0),1)
    for name,expect in [("3_1",-2), ("6_1",0)]:
        assert rasmussen(calc,[list(r) for r in Link(name).PD_code(min_strand_index=1)])==expect
    for file in sorted((Path(__file__).resolve().parents[1]/"bands"/"candidates").glob("*.json")):
        pd=json.loads(file.read_text())
        print(file.name,rasmussen(calc,[[x+1 for x in row] for row in pd]),flush=True)
