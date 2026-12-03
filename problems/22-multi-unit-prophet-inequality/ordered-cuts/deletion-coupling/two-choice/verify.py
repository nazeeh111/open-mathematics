"""Check optimal-flow deletion using rational bounds for the race coordinates."""
from pathlib import Path
from runpy import run_path
from fractions import Fraction as Q
import json

def coordinate_oracle(loss=Q(0)):
    family = Path(__file__).resolve().parents[2] / "rank-repair/family"
    tools = run_path(str(family / "verify.py"))
    game = run_path(str(tools["CUTS"] / "finite-search/search.py"))
    beta = run_path(str(tools["PROBLEM"] / "extremal/beta-potentials/verify.py"))
    boxes = {}
    for item in json.loads((family / "certificates.json").read_text()):
        n = item["horizon"]
        m = n-2
        lower, _ = beta["bounds"]({"k":2,"m":m,"x":item["potential"]})
        cuts = []
        for q, word in item["cuts"]:
            q = Q(q)
            c, coef = game["affine_cut"](2,m,word,q)
            cuts.append(((lower-loss)*game["benchmark"](2,n,q)-c,coef))
        boxes[n] = tools["coordinate_box"](2*m,cuts,item["coordinate_multipliers"])
    def u(n,a,b,side):
        if a==0: return 1
        if a==3: return 0
        return boxes[n][(a-1)*(n-2)+b-1][side]
    return u

def main():
    u = coordinate_oracle()
    for n in (9,10,11):
        R=n-2
        selection = min(min(u(n-1,a,b,0)-u(n,a,b,1),
                            u(n,a,b+1,0)-u(n-1,a,b,1))
                        for a in (1,2) for b in range(1,R))
        rejection = min(
            sum(u(n,a,b,0)-u(n,a+1,b,1) for b in range(l,r+2))
            -sum(u(n-1,a,b,1)-u(n-1,a+1,b,0) for b in range(l,r+1))
            for a in range(3) for l in range(1,R) for r in range(l,R))
        assert selection>0 and rejection>0
        intervals = []
        masses = []
        for a in (1,2):
            masses.append(u(n,a,2,0)-u(n,a,1,1))
            assert masses[-1]>0
            lo = (u(n-1,a,1,0)-u(n,a,1,1))/(u(n,a,2,1)-u(n,a,1,0))
            hi = (u(n-1,a,1,1)-u(n,a,1,0))/(u(n,a,2,0)-u(n,a,1,1))
            assert 0 <= lo <= hi <= 1
            intervals.append((lo,hi))
        assert max(lo for lo,hi in intervals)>min(hi for lo,hi in intervals)
        distance = (max(lo for lo,hi in intervals)-min(hi for lo,hi in intervals))/(1/masses[0]+1/masses[1])
        assert distance > Q(1,100000)
        print(n, float(distance), selection, rejection, [(float(lo),float(hi)) for lo,hi in intervals])

if __name__=="__main__":
    if not __debug__: raise SystemExit("Run without -O.")
    main()
