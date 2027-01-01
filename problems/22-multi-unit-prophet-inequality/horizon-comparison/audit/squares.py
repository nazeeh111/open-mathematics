"""Independent exact check of the real inequalities in integers.md.

Read the profiles and slopes from the worked Lean example. Ignore the
approximate roots and the prepared upper bounds on the time differences.
Use the true one-variable extrema and minimize each bivariate quadratic
on the square without subdivision. No output from this file is used by Lean.
"""
import ast
from fractions import Fraction
from functools import cache
from pathlib import Path
import re

HERE = Path(__file__).resolve().parents[1] / "anc"


def values(s):
    return ast.literal_eval(s.replace("⟨", "(").replace("⟩", ")"))


def source(ending):
    return (HERE / ("ClockSixtyFive"+ending+".lean")).read_text()


def pieces(data, start=0):
    pos, last = 0, start
    for a, b, (l, m, r) in data:
        assert (pos, last) == (a, l) and a < b
        pos, last = b, r
    assert pos == Y


def edge(a,b,c):
    # a + b x + c x² on [0,1]. An interior minimum needs 0 < -b < 2c.
    return a >= 0 and a+b+c >= 0 and (not 0 < -b < 2*c or b*b <= 4*a*c)


def square(a,b,c,d,e,f):
    """Nonnegativity of a + bx + cy + dx² + exy + fy² on [0,1]²."""
    if not (edge(a,b,d) and edge(a,c,f) and edge(a+c+f,b+e,d) and edge(a+b+d,c+e,f)):
        return False
    det = 4*d*f-e*e
    if d > 0 and det > 0:
        x, y = e*c-2*f*b, e*b-2*d*c
        if 0 < x < det and 0 < y < det:
            return 2*a*det+b*x+c*y >= 0
    # A minimum with a singular Hessian is also reached on the boundary
    # by moving from a stationary point along a null direction.
    return True


def power(z):
    l, m, r = z
    return l, 2*(m-l), l-2*m+r


def restriction(parent, profile):
    """Compare the restriction of the actual parent polynomial at all y."""
    a,b,data = parent
    (c,d,x), = [row for row in profile if row[0] <= a and b <= row[1]]
    u,v,w = power(data)
    i,j,k = power(x)
    t, h, q = a-c, b-a, d-c
    assert edge((i-u)*q*q+j*t*q+k*t*t, j*h*q+2*k*t*h-v*q*q, k*h*h-w*q*q)


def lines(parent, slopes, mult, adjust, scale, child):
    """Check all child pieces, including those discarded by the fast scan."""
    a,b,data = parent
    u, v = slopes
    v -= u
    A,B,C = power(tuple(mult*x+y for x,y in zip(data,adjust,strict=True)))
    h = b-a
    for c,d,x in child:
        i,j,k = power(x)
        D = 2*mult
        assert square(scale*(A+D*u*(c-a))-i,
                      scale*(B+D*(v*(c-a)-u*h)),
                      scale*D*u*(d-c)-j,
                      scale*(C-D*v*h),
                      scale*D*v*(d-c), -k), (parent,c,d)


@cache
def direction(t,u,v,discount):
    # The maximum of 1-ax-(1-x/L)_+^L on x>=0 occurs at
    # L(1-a^(1/(L-1))) for 0<=a<=1 and at zero for a>=1.
    scale = T*S*P
    a = t*S*P-discount*u*T
    if a < 0:
        return False
    if a >= scale:
        return u >= v
    z = (u-v)*T*P-scale+(n+1)*a
    return z >= 0 and z**n*scale >= n**n*a**(n+1)


def charge(a,r):
    # R must dominate max over lambda>=0 of K A lambda - mu lambda^(j+1).
    # A,R use denominator E while mu uses denominator S.
    return r >= 0 and (j+1)**(j+1)*(2*Y*mu)*r**j >= j**j*max(K*a,0)**(j+1)


def node(w,lo,hi,t,l,fee,tickets):
    pieces(row[0] for row in tickets)
    wall = []
    for (a,b,U),(c,d,V),(e,f,W) in zip(w,lo,hi,strict=True):
        assert a == c == e and b == d == f
        wall.append((a,b,tuple(l*(P*x-fee)-T*(z-y)
                               for x,y,z in zip(U,V,W,strict=True))))
    pieces(wall,-l*fee)
    for parent,left,right,A,R,_ in tickets:
        restriction(parent,w)
        for u,v,d,_ in [left,right]:
            assert direction(t,u,v,1) and direction(t,u,d,0), (t,u,v,d)
        for a,r in zip(A,R,strict=True):
            assert charge(a,r)
        lines(parent,(left[0],right[0]),1,A,1,w)
        lines(parent,(left[2],right[2]),1,(0,0,0),1,w)
        lines(parent,(left[1],right[1]),P,tuple(-v for v in R),l,wall)
    return len(tickets), 3*len(tickets)*len(w)


data = source("Profiles")
n,j,K,P,mu,Y,S,T,_ = values(re.search(r"^def spec : Grid := (.+)$", data,re.M)[1])
E = 2*Y*S
B = int(re.search(r"^def height : ℤ := (\d+)",data,re.M)[1])


def main():
    assert (n,j,K,P) == (1023,13,65,6200) and min(mu,Y,S,T) > 0
    rows = re.findall(r"def r(\d+) : List Block := (\[.*?\])",data,re.S)
    assert [key for key,_ in rows] == [f"{i:03}" for i in range(53)]
    profiles = [values(s) for _,s in rows]
    for w in profiles:
        pieces(w)
        for _,_,x in w:
            a,b,c = power(x)
            assert edge(B-a,-b,-c)
    t,slope,_,debit = values(re.search(r"def initial : StartData :=\s*(⟨.*?⟩)",source("Start"))[1])
    assert 0 < t <= T <= P*t and 0 <= slope*T <= P*S*t
    assert debit*t <= 2*Y*slope*T and charge(E,debit)
    for a,b,z in profiles[0]:
        assert z == (2*slope*a, slope*(a+b), 2*slope*b)
    cost, count, pairs = 0, 0, 0
    table = source("Comparison")
    order = ",".join(f"a{i:02}" for i in range(26))
    assert f"def panels : List Interval := [{order}]" in table
    for i in range(26):
        width,fee,refs = re.search(rf"def a{i:02} : Interval := ⟨(\d+),(\d+),([^⟩]*)⟩",table).groups()
        assert refs == f"r{2*i+1:03},r{2*i+2:03},n{3*i:03},n{3*i+1:03},n{3*i+2:03}"
        width,fee = int(width),int(fee)
        assert width>0 and fee>=0
        nodes = re.findall(r"def n(\d+) : Parcel := (⟨.*?⟩)\s*#time",source(("Band" if i<3 else "Quick")+f"{i:02}"),re.S)
        assert len(nodes)==3
        for pos,(name,raw) in enumerate(nodes):
            assert int(name)==3*i+pos
            _,_,tickets = values(raw)
            m = 2*i+pos
            number, comparisons = node(profiles[m], profiles[2*i+int(pos==2)],
                                       profiles[2*i+1+int(pos>0)], t+pos*width,
                                       width*(2 if pos==1 else 1),fee,tickets)
            count += number
            pairs += comparisons
        t += 2*width
        cost += 2*width*fee
    assert t==T and cost==14143310853144437723938816
    assert f"theorem checked : Integer.valid spec initial height {cost} r000 panels = true" in table
    assert Fraction(B*T+cost,E*T)==Fraction(31064075674436822667,24544617969169203200)
    assert Fraction(mu,S)==Fraction(15840157728839,1125899906842624)
    print("All 26 time intervals and 78 coefficient tests passed")
    print(count, "parent intervals and", pairs, "quadratics on full squares")
    print("Exact cost",Fraction(B*T+cost,E*T))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled")
    main()
