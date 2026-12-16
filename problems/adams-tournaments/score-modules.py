"""Check the score constants and the marked coefficient rule using integer counts."""
from fractions import Fraction as F
from itertools import combinations, permutations, combinations_with_replacement
from math import comb
from pathlib import Path
import re
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled")
here = Path(__file__).resolve().parent
paper = here / "score-gaps.tex"
if not paper.is_file():
    paper = here.parent / "score-gaps.tex"
source = paper.read_text()
rows = [list(map(int, x.split("&"))) for x in re.findall(r'^([0-9-]+(?:&[0-9-]+){8})',source,re.M)]
assert len(rows)==10
verts = [tuple(F(z,2) for z in row[:6]) for row in rows]
def Q(v):
    x,y,z,q,w,t=v
    p,s,u=t-x-q,t-y,1-2*t-z-w
    a,b=x+y+z,q+w
    B0=2*(x+q)*p+2*y*s+(x+q+y)*u+(z+w)*(p+s)-4*x*q-2*x*w-2*z*q+2*y*w
    B=B0-F(2,5)*((y+z)*s+y*u-a*((1-a)/2-b))
    D=(2*t+a+b-(a-b)**2)/16
    return F(149,100)*B+D
checks=[]
for i,j in combinations_with_replacement(range(10),2):
    vi,vj=verts[i],verts[j]
    dot=sum(x*y for x,y in zip(rows[i][6:],rows[j][6:]))
    z=2*Q([(x+y)/2 for x,y in zip(vi,vj)])-(Q(vi)+Q(vj))/2+F(dot,500**2)
    checks.append((F(497,1000)-z,i,j))
assert min(checks)==(F(67,125000),0,0)
u=F(9,25)
e=lambda x:x/(1-x*x)-F(149,100)*x
slope=(1+u*u)/(1-u*u)**2-F(149,100)
assert slope>0 and e(u)-u*slope>-F(1,8) and e(F(637,1000))<F(1,8)
theta=F(499,500)
margin=theta-2*(theta*F(497,1000)+(1-theta)*F(11,10))
rho=F(2,3)
dz=4*(1-rho**3/(1-rho**4)-rho**4/(1-rho**2)/(1-rho**4))
assert margin==F(397,250000) and dz==F(244,325)
print(f"{len(checks)} Gram entries, least slack {min(checks)[0]}, rounded margin {margin}, analytic lower bound {dz}")

# Count tuples directly by cutting injective words. No cycle rooting multiplicities occur here.
def path_counts(n,A):
    count=Counter()
    for l in range(1,n+1):
        for word in permutations(range(n),l):
            forbidden=sum(1<<i for i,e in enumerate(zip(word,word[1:])) if e not in A)
            for cuts in range(1<<(l-1)):
                if forbidden & ~cuts == 0:
                    count[l,1+cuts.bit_count()]+=1
    return count
def cycles(n,A):
    counts=Counter()
    for l in range(3,n+1):
        for word in permutations(range(n),l):
            if word[0]==min(word) and all(e in A for e in zip(word,word[1:]+word[:1])):
                counts[l]+=1
    return counts

# For a fixed arc, root each contributing cyclic order at that oriented step
# (either sense), remove it, and expand the remaining product ∏(A_uv + w/2).
# out[l,m] is 2^(m+1) times the degree-m coefficient of the derivative.
def marked(n,A,arc):
    i,j=arc
    out=Counter()
    for l in range(3,n+1):
        for mid in permutations(sorted(set(range(n))-{i,j}),l-2):
            for a,b,direction in [(i,j,1),(j,i,-1)]:
                path=(b,)+mid+(a,)
                missing=sum(e not in A for e in zip(path,path[1:]))
                for m in range(missing,l):
                    out[l,m]+=direction*comb(l-1-missing,m-missing)
    return out
tested=checked=0
for n in range(3,6):
    pairs=list(combinations(range(n),2))
    masks=range(1<<len(pairs)) if n<=4 else [0,5,27,117,281,353,463,568,749,931,1023]
    for mask in masks:
        A={pair if (mask>>k)&1 else pair[::-1] for k,pair in enumerate(pairs)}
        before=path_counts(n,A)
        C=cycles(n,A)
        tested+=1
        for arc in A:
            after=(A-{arc})|{arc[::-1]}
            paths=path_counts(n,after)
            count=cycles(n,after)
            coeff=marked(n,A,arc)
            checked+=1
            for l in range(1,n+1):
                assert coeff[l,0]==C[l]-count[l]
                for m in range(1,l+1):
                    assert m*coeff[l,m]==before[l,m]-paths[l,m]
                    if m>=l-1:
                        assert coeff[l,m]==0
print(f"Checked every arc on {tested} tournaments of orders 3 through 5 ({checked} reversals), all lengths and tuple sizes. Coefficients agree.")

# Check mixed cycles independently on a 4-vertex module and 3 outside vertices.
# Use all choices of module orientation relative to the exterior and both types of 3-tournament.
n=4
V=range(4,7)
A={(0,1),(1,2),(2,3),(3,0),(2,0),(3,1)}
h=path_counts(n,A)
patterns=0
for ext in [{(4,5),(5,6),(6,4)},{(4,5),(5,6),(4,6)}]:
    for mask in range(8):
        ambient=A|ext|{(k,x) if mask>>(k-4)&1 else (x,k) for k in V for x in range(n)}
        total=cycles(7,ambient)
        reconstructed=cycles(n,A)
        reconstructed[3]+=int((6,4) in ext)
        for size in range(1,4):
            for order in permutations(V,size):
                if order[0]!=min(order):
                    continue
                links=list(zip(order,order[1:]+order[:1]))
                for gaps in range(1,1<<size):
                    if all(((a,0) in ambient and (0,b) in ambient) if (gaps>>k)&1 else (a,b) in ext for k,(a,b) in enumerate(links)):
                        for l in range(1,n+1):
                            reconstructed[size+l]+=h[l,gaps.bit_count()]
        assert reconstructed==total
        patterns+=1
print(f"Reconstructed all cycle lengths by exterior gaps for {patterns} ambient tournaments of order 7.")

# Four outside vertices permit two separate visits to H. Compare before and after a reversal.
V=range(4,8)
ext={(4,5),(5,6),(6,7),(7,4),(4,6),(5,7)}
two_visits=0
for inner in [A,A-{(2,0)}|{(0,2)}]:
    h=path_counts(n,inner)
    for mask in [3,5,6,9,10,12]:
        ambient=inner|ext|{(k,x) if mask>>(k-4)&1 else (x,k) for k in V for x in range(n)}
        total=cycles(8,ambient)
        reconstructed=cycles(n,inner)+cycles(4,{(a-4,b-4) for a,b in ext})
        for size in range(1,5):
            for order in permutations(V,size):
                if order[0]!=min(order):
                    continue
                links=list(zip(order,order[1:]+order[:1]))
                for gaps in range(1,1<<size):
                    if all(((a,0) in ambient and (0,b) in ambient) if (gaps>>k)&1 else (a,b) in ext for k,(a,b) in enumerate(links)):
                        two_visits+=int(gaps.bit_count()==2)
                        for l in range(1,n+1):
                            reconstructed[size+l]+=h[l,gaps.bit_count()]
        assert reconstructed==total
assert two_visits>0
print(f"Reconstructed all cycle lengths in 12 further tournaments of order 8. Included {two_visits} feasible two-visit gap specifications.")
