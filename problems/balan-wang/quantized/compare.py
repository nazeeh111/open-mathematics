"""Certify the finite-grid design comparisons and the one-row example."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from math import comb,lcm
import argparse
import audit
import cell
import box


HERE = Path(__file__).resolve().parent


def strict_energy(rows,level):
    """Test every shifted column Gram matrix by exact LDL pivots."""
    n,m = len(rows),len(rows[0])
    weights = list(map(cell.norm,rows))
    for b in combinations(range(n),m):
        den = lcm(level.denominator**2,*[weights[k] for k in b])
        mat = [[sum(rows[k][i]*rows[k][j]*(den//weights[k]) for k in b)
                -(level.numerator**2*(den//level.denominator**2) if i==j else 0)
                for j in range(m)] for i in range(m)]
        for i in range(m):
            cell.need(mat[i][i]>0,"score threshold")
            for j in range(i+1,m):
                for k in range(i+1,m):
                    mat[j][k] = mat[i][i]*mat[j][k]-mat[j][i]*mat[i][k]
    return comb(n,m)


def ratio_bounds():
    """The 47-sensor pair is from the published witness, at changed scales."""
    a = cell.directions(cell.read(HERE.parent/"dispersion/large/mod-24.json"))
    w = cell.read(HERE.parent/"pairs/witness/mod-24-1-omega.json")
    v,h = [[x+s*y for x,y in zip(w["x"],w["y"],strict=True)] for s in (1,-1)]
    r = a[16]
    for z in (v,h):
        cell.need(sum(cell.dot(z,r0)==0 for r0 in a)==23,"normal")
    cell.need(all(i==16 or cell.dot(r0,v)*cell.dot(r0,h)==0
                  for i,r0 in enumerate(a)),"one exceptional row")
    P,Q = [F(cell.norm(r)*cell.norm(z),cell.dot(r,z)**2) for z in (v,h)]
    R = F(abs(cell.dot(v,h))*cell.norm(r),abs(cell.dot(r,v)*cell.dot(r,h)))
    J = audit.up(Q/(4*P))
    L0 = audit.up(P*J**2+R*J+Q/4)
    L = 2**22-1
    cell.need(J==1825052 and P<=Q and L0==4116981 and L0<=L,"threshold")
    cell.need(F(1363101,10**6)**2 < Q/L**2 < F(1363102,10**6)**2,"endpoint")
    print("Sensor 17. First sharp interval count for this split",L0,"center",J)


def saved(name):
    r = cell.read(HERE/"records"/(name+".json"))
    audit.both(cell.read(HERE.parent/"orbits/unit"/(name+".json")),r)
    return r


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--make",type=Path,help="recompute the fitted-design record to this new file")
    opt = p.parse_args()
    fitted = cell.read(HERE/"fitted.json")
    store = HERE/"fitted-result.json"
    if opt.make:
        r = dict(one=cell.solve(fitted,[15,255,4095]),box=box.solve(fitted))
        cell.save(r,opt.make)
        return
    record = cell.read(store)
    audit.both(fitted,record)
    # Old minimax >= 1/(2 L h). New minimax <= sqrt(3)*H/L
    # if a half-step of additional amplitude error is allowed.
    s = saved("random-4")
    need = cell.need
    old_h2 = F(*s["one"]["h2"])
    need(s["one"]["threshold"]==146,"old threshold")
    b = record["box"]
    H = F(b["upper"],10**b["digits"])
    need(H<F("10.543"),"fitted H")
    need(12*H*H*old_h2<F("0.24")**2,"minimax reduction")
    need(16*H*H*old_h2<F("0.28")**2,"consistent fit reduction")
    omega = F("0.1793")
    need(strict_energy(fitted["rows"],omega)==35,"block count")
    need(16*7*old_h2<F("0.39")**2*omega*omega,"amplitude least squares reduction")
    print("Verified all 35 fitted Gram lower bounds. Unit-ball signals, distance up to sign.")
    print("Seven sensors, L >= 146 intervals, extra amplitude error at most half a step.")
    print("Relative to the original design's worst-case minimax error, the fitted design")
    print("reduces the worst-case bound by over 76% for minimax, 72% for a consistent fit")
    print("and 61% for global amplitude least squares.")
    # No added error in the separate thirteen-sensor comparison.
    f = saved("fourier-7")["one"]
    g = saved("free-7")["box"]
    ratio2 = 3*F(*f["h2"])*F(g["upper"],10**g["digits"])**2
    need(f["threshold"]==63 and ratio2<F("0.92")**2,"reference comparison")
    print("Thirteen sensors, L >= 63, no added noise. Minimax error improves by over 8%.")
    ratio_bounds()


if __name__=="__main__":
    main()
