"""Certificate for the finite vertex bound in points.md.

Run after compiling tilt.cpp. No imports from the upstream repositories.
The hole knots come from O'Neill et al., partial wave W_V, in their
November 24, 2026 manuscript (section 'The wave datum W_V').
"""
import argparse
import json
from math import isqrt
from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output

U = 10**12
W = 923111560246
SCALE = 10**18
HEIGHT = 540000000
HOLE = [3673765364,3465107313,3256662786,3047757021,2838089895,2618266220,
        2383876640,2150249605,1916357203,1681629236,1446502958,1211236622,
        975983025,741894261,509856145,302302446,25666952,0]
B = 112500000000
C = 15970000000000
E = 3030000000000
K = 13*B
ALPHA, BETA = 830,125    # out of 1000
BLANK = 71152801254159
CONE = 7300000000
A, D = 5300000000,7348000000   # separation distances
PL, PH = Q(314159,100000),Q(355,113)
N = 11160


def check(ok, why="certificate failed"):
    if not ok:
        raise ArithmeticError(why)


def up(p,q):
    return -((-p)//q)


def floor_width(y):
    i,s = divmod(abs(y),HEIGHT)
    if i>=17:
        return 0
    return ((HEIGHT-s)*HOLE[i]+s*HOLE[i+1])//HEIGHT


def overlap(x,y):
    # x,y upper bounds on absolute components in units 10^-12.
    # Integrate the positive part of each lower chord. Return units
    # of 10^-18 in the probability space. Round down only.
    lo,hi = y-17*HEIGHT,17*HEIGHT
    if lo>=hi or x>=2*HOLE[0]:
        return 0
    pts = sorted({t for k in range(-17,18)
                  for t in (k*HEIGHT,k*HEIGHT+y) if lo<=t<=hi})
    check(pts[0]==lo and pts[-1]==hi)
    def bottom(t):
        a,b = floor_width(t),floor_width(t-y)
        return min(2*a,2*b,a+b-x)
    left,prev = pts[0],bottom(pts[0])
    twice = 0
    for t in pts[1:]:
        v=bottom(t)
        a,b=sorted((prev,v))
        if a>=0:
            twice+=(a+b)*(t-left)
        elif b>0:
            twice+=b*b*(t-left)//(b-a)
        left,prev=t,v
    return twice*SCALE//(2*U*W)


def forest():
    check(HOLE[-1]==0 and all(a>=b for a,b in zip(HOLE,HOLE[1:])))
    check((4*HOLE[0]**2)*4*U**2+CONE**4 < 4*D**2*U**2)
    check(2*CONE+2*HOLE[0]<2*W and (2*D+A)<U*2//100)
    check((2*D+A)**2<15*A*A)
    q=up(2*HEIGHT*sum(a+b for a,b in zip(HOLE,HOLE[1:]))*SCALE,U*W)
    check(q<=BLANK,("blank",q))
    steps=16384
    h=[]
    for i in range(1,steps+1):
        x=up(CONE*i,steps)
        y=up(CONE**2*i*i,2*U*steps**2)
        z=overlap(x,y)
        # A common rounding scale for taking the smaller credit.
        h.append(min(h[-1],z) if h else z)
    unit=int(Q(2*CONE*sum(h),steps*U)/PH)
    check(unit>=B,("unit",unit))
    rows=[]
    for d,cap,target,rho in [(A,26100000000000,C,340),(D,7200000000000,E,750)]:
        count=8192
        total=0
        for i in range(count):
            x=up(d*(count*count-i*i),count*count+i*i)
            y=up(d*2*count*(i+1),count*count+(i+1)**2)
            common=min(overlap(x,y),cap)
            total+=common*2*count//(count**2+(i+1)**2)
        short=int(2*total/PH)
        keep=sum(max(0,t-cap) for t in h)*1000//sum(h)
        rows.append([short,keep])
        check(short>=target and keep>=rho,("short",rows))
    return dict(blank=q,unit=unit,short=rows)


def variance(n,m):
    # Multiply V by n to have integer coefficients.
    return n*(n*(n-1)-840*(m-22*n+253)+m)-2*m*m


def check_boxes(risks):
    n=N
    # Interval arithmetic for the two parameters m and number of ordered
    # pairs farther than two. Use only weak upper bounds on both.
    start=315529
    step=24
    parts=64
    maximum=-1
    worst=[]
    cases=0
    while variance(n,start)>=0:
        m,M=start,start+step-1
        v=variance(n,m)
        check(0<=v*2<n**3)
        # gamma = max(B^2 a^2 / (2(C-2MBa/n)), B^2 b^2 / (...)).
        for coeff,benefit in [(ALPHA,C),(BETA,E-K)]:
            check(benefit*1000*n>2*M*B*coeff)
        gamma=max(Q(B*B*coeff*coeff*n,2000*(benefit*1000*n-2*M*B*coeff))
                  for coeff,benefit in [(ALPHA,C),(BETA,E-K)])
        for j in range(parts):
            cases+=1
            # r <= num/den, H <= Hn/Hd.
            num,den=v*(j+1),parts*n**3
            Hn,Hd=v*(parts-j),parts*n
            # eta <= r + sqrt(n H r(1-r)/(4m^2)).
            rad=up(n*Hn*num*(den-num)*SCALE**2,4*m*m*Hd*den*den)
            eta=up(num*SCALE,den)+isqrt(rad)+1
            idx=max(0,(25*SCALE-50*eta)//SCALE)
            risk=risks[idx]
            check(risk>B)
            bound=n*BLANK+M*(risk-B)+min(M*B,up(gamma.numerator*Hn,gamma.denominator*Hd))
            if bound>maximum:
                maximum=bound
                worst=[m,M,j,idx]
        start+=step
    check(maximum<SCALE,("final",n,maximum,worst))
    return dict(n=n,edge_upper=start-1,boxes=cases,maximum=maximum,box=worst)


def verify(executable):
    hole=forest()
    raw=json.loads(check_output([str(executable.resolve())],text=True))
    check((raw["levels"],raw["rows"],raw["denominator"])==(26,1251,2*10**35))
    check(len(raw["integrals"])==26)
    costs=[up(2*v*U*SCALE*PL.denominator,raw["denominator"]*W*PL.numerator)
           for v in raw["integrals"]]
    return dict(scale=SCALE,forest=hole,angle_costs=costs,**check_boxes(costs))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument("executable",type=Path)
    print(json.dumps(verify(parser.parse_args().executable),indent=2))
