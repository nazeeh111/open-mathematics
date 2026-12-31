"""Original-unit requests and the large-remainder construction. Run python3 -B."""
from collections import Counter
from math import gcd
from pathlib import Path
import subprocess
import sys

from audit_threshold import check, clear, crt, replay, target
from threshold import Blueprint, certificate, classify


def reduce_backwards(word,m):
    result = []
    for letter,power in reversed(word):
        if result and result[-1][0]==letter:
            power += result.pop()[1]
        if power%m:
            result.append((letter,power%m))
    return result


def roots(plan):
    # Recompute from the original dimensions, before any scaling or cuts.
    for m,owner in zip((plan.a,plan.b),plan.lists):
        word = []
        for p in owner.roots:
            word.extend(p.prefix)
            word.extend([(0,p.w),(1,p.h),(0,-p.w),(1,-p.h)])
            word.extend((k,-h) for k,h in reversed(p.prefix))
        word.extend([(1,plan.H),(0,plan.W),(1,-plan.H),(0,-plan.W)])
        check(not reduce_backwards(word,m),"initial list product")
        check(sum(p.w*p.h for p in owner.roots)==plan.t,"initial loss")


def check_instance(a,b,u,v,j,negative=False):
    t = u*v+b*j
    check(u+v<=b and 2*a*b+a*a<=4*t<4*a*b,"fixture")
    s = -1 if negative else 1
    W,H = crt(a,b,1,s*u),crt(a,b,t,s*v)
    before,N,U = target(W,H,a,b)
    check(U==N and before==N-1 and W*H%(a*b)==t,"fixture count")
    p = Blueprint(W,H,a,b,floor=True)
    check(p.K==p.k==p.t==t and p.short==2_000_000,"exact target")
    roots(p)
    check(classify(W,H,b,a,N) is True and classify(W,H,b,a,N+1) is False,"sharp")
    check(classify(W,H,b,a,N-1) is True,"penultimate")
    prior = Blueprint(W,H,a,b)
    check(prior.K==p.K+a*b,"earlier count")
    return p


def check_branches():
    examples = [
        (100,153,52,52,49,"north","companion"),
        (100,157,51,53,49,"east","companion"),
        (100,127,100,25,50,"supplement","untrimmed"),
        (100,323,122,110,45,"north","height"),
        (100,323,110,122,45,"east","width"),
        (4,11,3,5,1,"east","none"),
        (4,11,5,3,1,"north","none"),
        (2,3,1,1,1,"supplement","width")]
    for a in (2888,2889,65537):
        u = 52*a//100
        b = a+u+1
        while gcd(a,b)>1:
            b += 1
        for k in (0,1):
            examples.append((a,b,u-k,u,(a-1)//2,"east" if k else "north","companion"))
    stats = Counter()
    branches = Counter()
    for a,b,u,v,j,side,change in examples:
        for neg in (False,True):
            p = check_instance(a,b,u,v,j,neg)
            check((p.start,p.adjustment)==(side,change),f"restoration at {(a,b,u,v,j,neg,p.start,p.adjustment)}")
            branches[side,change] += 1
            if a<=100:
                replay(p,stats)
    print("Targeted plans",sum(branches.values()),dict(branches),flush=True)
    print("Exact geometry",dict(stats),flush=True)


def check_small():
    stats = Counter()
    for a,b in [(2,3),(2,5),(3,4),(3,7),(4,5),(4,11),(5,7)]:
        P = a*b
        for x in range(P):
            for y in range(P):
                W,H = 2_000_000*P+x,2_000_000*P+y
                k,N,U = target(W,H,a,b)
                t = x*y%P
                expect = False if U<N else (True if 4*t>=2*P+a*a else None)
                check(classify(W,H,a,b,N) is expect,"five-input floor decision")
                check(classify(W,H,b,a,k) is True,"lower request")
                check(classify(W,H,b,a,N+1) is False,"area exclusion")
                stats["residue pairs"] += 1
                if expect:
                    p = Blueprint(W,H,a,b,floor=True)
                    roots(p)
                    check(p.K==t and p.W*p.H==p.P*N+t,"floor target")
                    stats["floor"] += 1
                    if 4*t==2*P+a*a:
                        stats["equality"] += 1
                elif expect is None:
                    stats["undecided"] += 1
                else:
                    stats["Barnes exclusion"] += 1
    print("Residue arithmetic",dict(stats),flush=True)


def check_addresses():
    cases = [
        (88_000_025,88_000_038,4,11,176_000_126_000_021),
        (10_010_068,10_010_080,11,13,700_710_360_037),
        (92_000_011,92_000_011,2,23,184_000_044_000_000),
        (88_000_001,88_000_025,4,11,176_000_051_999_999)]
    for W,H,a,b,n in cases:
        z = certificate(W,H,a,b,n)
        check(z.count==n and z.scale==1,"normalized witness")
        for g in (3,2**80):
            # Both original walls carry an incomplete scaled unit.
            A,B = W*g+g-1,H*g+1
            q = certificate(A,B,b*g,a*g,n)
            check(q.count==n and q.scale==g,"scaled witness")
            for i in (0,n//2,n-1):
                p = q.tile(i)
                check(p==tuple(g*v for v in z.tile(i)),"scale")
                x,y,w,h = p
                check(0<=x<x+w<=A and 0<=y<y+h<=B and
                      sorted((w,h))==[g*a,g*b],"scaled coordinates")
            for bad in (-1,n,True):
                try:
                    q.tile(bad)
                except IndexError:
                    continue
                raise ArithmeticError("invalid tile rank accepted")
    W,H,a,b,n = cases[1]
    check(classify(W,H,a,b,n+1) is None,"last unknown")
    check(classify(W-143,H,a,b,n-H) is None,"below tight wall")
    check(certificate(W,H,a,b,n+1) is None,"no floor witness")
    W,H,a,b,n = cases[0]
    check(classify(W-44,H,a,b,n-H) is None,"below wall")
    check(certificate(W,H,a,b,n+1) is None,"upper exclusion")
    W,H,a,b,n = cases[-1]
    check(classify(W,H,a,b,n+1) is None,"below remainder")
    for args in ((0,1,1,1,1),(1,1,1,1,True),(1,1,1,-1,1),(1.5,1,1,1,1)):
        try:
            classify(*args)
        except ValueError:
            continue
        raise ArithmeticError("invalid input accepted")
    print("Original-unit witnesses",len(cases)*3,flush=True)


def check_bars():
    count = 0
    for b in range(1,9):
        for W in range(1,2*b+3):
            for H in range(1,2*b+3):
                r,s = W%b,H%b
                n = ((W*H-min(r*s,(b-r)*(b-s)))//b if min(W,H)>=b
                     else max((W//b)*H,(H//b)*W))
                check(classify(W,H,b,1,n+1) is False,"bar upper")
                if n:
                    z = certificate(W,H,b,1,n)
                    tiles = [z.tile(i) for i in range(n)]
                    clear(W,H,tiles)
                    check(all(sorted(t[2:])==[1,b] for t in tiles),"bar orientation")
                    count += 1
    check(classify(1,3,2,4,1) is False,"zero normalized wall")
    print("Bar layouts",count,flush=True)


def check_cli():
    reader = str(Path(__file__).with_name("threshold.py"))
    for argv,expected in [
        ("88000025 88000038 4 11 176000126000021 --tile 0","YES\n87999549 0 11 4"),
        ("88000025 88000038 4 11 176000126000022","NO"),
        ("10010068 10010080 11 13 700710360037 --tile 0","YES\n10009441 143 13 11"),
        ("10010068 10010080 11 13 700710360038","UNKNOWN"),
        ("92000011 92000011 2 23 184000044000000","YES"),
        ("92000011 92000011 2 23 184000044000001","NO"),
        ("0b1011 0b1001 1 6 16 --tile 15","YES\n4 3 1 6")]:
        out = subprocess.check_output([sys.executable,"-B",reader,*argv.split()],text=True)
        check(out.strip()==expected,"CLI on "+argv)
    print("Seven command-line checks passed.")


if __name__=="__main__":
    check_branches()
    check_small()
    check_addresses()
    check_bars()
    check_cli()
