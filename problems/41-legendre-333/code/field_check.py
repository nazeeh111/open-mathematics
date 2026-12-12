"""Validate all finite-field cuts independently, including all input ranges."""
from pathlib import Path
from sys import argv
from math import isqrt


def require(ok, message):
    if not ok:
        raise ValueError(message)


def periods(p, e):
    """Check the twelve period residues by polynomial arithmetic, using no
    field-generation code. Mod x^3-e_0 x^2+e_6 x-1 the class x has order 37.
    Thus substitution of a root yields all the required equalities.
    """
    require(all(0 <= t < p for t in e), "period range")
    powers = [(1, 0, 0)]
    for j in range(37):
        a,b,c = powers[-1]
        powers.append((c, (a-c*e[6]) % p, (b+c*e[0]) % p))
    require(powers[37] == powers[0] and (e[6]-e[0]) % p, "nontrivial root of order 37")
    for h in range(12):
        s = [powers[pow(2,h+12*j,37)] for j in range(3)]
        require(tuple(sum(v) % p for v in zip(*s)) == (e[h],0,0), "period evaluation")


def check(data):
    seen = {}
    a_by_case = {}
    for line in Path(data).read_text().splitlines():
        z = tuple(map(int,line.split()))
        require(len(z)==42, "wrong job width")
        i,j = z[:2]
        a,y = z[2:14],z[14:26]
        p,r,w,v = z[26:30]
        e = z[30:]
        require(149<=p<=33821257 and 0<=r<4 and
                all(p%d for d in range(2,isqrt(p)+1)), "field characteristic")
        require((p%3==1 and 0<w<p and 0<v<p and (w+w*w+1)%p==0 and v==w*w%p)
                or (p%3==2 and w==v==0), "cube root")
        periods(p,e)
        require(all(abs(u) in (1,3) for u in a) and
                all(sum(a[t:t+4])==0 for t in (0,4,8)), "first array")
        require(all(abs(u) in (1,3,5,7,9) for u in y) and sum(y)==0, "pure profile")
        require(a_by_case.setdefault(i,(a,z[26:]))==(a,z[26:]), "inconsistent target")
        rows=seen.setdefault(i,[])
        require(j==len(rows) and y not in rows, "job id")
        rows.append(y)
        # A(w,z) in the basis 1,w, without the factor of one half.
        def mixed(index, conjugate):
            g=[3,-1,-1]
            for t in range(3):
                for h in range(12):
                    g[t]+=a[t*4+h%4]*e[(index+h)%12]
            if conjugate:
                g[1],g[2]=g[2],g[1]
            return g[0]-g[2],g[1]-g[2]
        for d in range(3):
            x0,x1=mixed(r+4*d,False)
            y0,y1=mixed(r+4*d+6,True)
            c=x0*y0-x1*y1-668
            f=x1*y0+x0*y1-x1*y1
            require((c+w*f)%p==0 and (w or f%p==0), "invalid product cut")
    counts = [4,4,4,4,2,10,2,4,4,3,3,2,4,1,10,2,2,2,2,2,3,4,3,3,3,3,10,10,10]
    require(sorted(seen)==list(range(29)) and
            [len(seen[j]) for j in range(29)]==counts, "incomplete job set")
    for rows in seen.values():
        for row in rows:
            require(row[4:]+row[:4] in rows, "rotation closure")
    print("29 cases, 120 distinct jobs, all 360 product cuts and rotation closure verified")


if __name__ == "__main__":
    check(argv[1])
