"""Certify scaled unequal four-tap gaps r=a*h and t=b*h at prime five."""
from argparse import ArgumentParser
from fractions import Fraction
import gzip
from itertools import product
import json
from math import gcd
from pathlib import Path
from tap_prefix_sat import CASES, OFFSETS, build_rows, cadical, orbits
from tap_prefix_lrat import conditions, core_orbit, solve_core
from tap_guard_verify import verify_row


def frame(a,b,q):
    return a*q.numerator,b*q.numerator,q.denominator


def cells(left,right,cuts):
    if left==right:
        return [(left,right)]
    inside=sorted({v for v in cuts if left<v<right})
    ends=[left,*inside,right]
    return list(zip(ends,ends[1:]))+[(v,v) for v in inside]


def rows_and_cuts(a,b,radius):
    # Coprime gaps make the h-grid a grid of integer linear combinations of r,t.
    _,u,v=min((abs(i)+abs(j),i,j) for i,j in product(range(-b,b+1),repeat=2) if a*i+b*j==1)
    rows=[];cuts=set()
    for i,j in product(range(-radius,radius+1),repeat=2):
        rows.append((u*i,v*i,j))
        for p,q,z in OFFSETS:
            slope=i-a*p-b*q
            if slope:
                cuts.add(Fraction(z-j,slope))
    return rows,cuts


def discover(a,b,solver,levels,cap):
    pending=[(Fraction(0),Fraction(1,2*b),CASES)]
    records=[]
    for radius in levels:
        new=[];rows,cuts=rows_and_cuts(a,b,radius)
        for left,right,eligible in pending:
            for low,high in cells(left,right,cuts):
                vertices=tuple(frame(a,b,q) for q in dict.fromkeys((low,high)))
                system=build_rows(rows,vertices)
                rest=set(eligible)
                for group in orbits(vertices):
                    choices=rest.intersection(group)
                    if not choices:continue
                    case=min(choices)
                    decision,used=solve_core(system,case,solver,cap)
                    if decision!='UNSAT':continue
                    orbit=core_orbit(system,used,case)
                    offs=[system.offsets[i] for i in used]
                    records.append(dict(radius=max(abs(v) for row in offs for v in row),
                       vertices=vertices,case=case,orbit=sorted(orbit),
                       rows=offs,guards=conditions(system,used)))
                    rest-=set(orbit)
                if rest:new.append((low,high,sorted(rest)))
        pending=new
        if not pending:break
    return records,pending


def covered(a,b,records):
    limits=Fraction(0),Fraction(1,2*b)
    for case in CASES:
        tests=[[((p*a+q*b,z),want) for (p,q,z),want in rec['guards']]
               for rec in records if case in set(map(tuple,rec['orbit']))]
        cuts={Fraction(-z,s) for test in tests for (s,z),_ in test if s}
        for left,right in cells(*limits,cuts):
            x=(left+right)/2
            if not any(all(((s*x+z>0)-(s*x+z<0))==w for (s,z),w in test) for test in tests):
                return False
    return True


if __name__=='__main__':
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('a',type=int);cli.add_argument('b',type=int)
    cli.add_argument('file',type=Path)
    cli.add_argument('--discover',action='store_true')
    cli.add_argument('--max-radius',type=int,default=16)
    cli.add_argument('--solver-seconds',type=int,default=2)
    args=cli.parse_args();a,b=args.a,args.b
    if not __debug__ or not (0<a<b and gcd(a,b)==1):raise ValueError("require coprime positive gaps a<b and exact checks")
    solver=cadical()
    if args.discover:
        levels=[r for r in (3,5,8,12,16,22,30) if r<=args.max_radius]
        records,pending=discover(a,b,solver,levels,args.solver_seconds)
        print('unresolved',len(pending),sum(map(lambda p:len(p[2]),pending)),flush=True)
        args.file.write_text(json.dumps(records,separators=(',',':'))+'\n')
    else:
        if args.file.suffix == ".gz":
            with gzip.open(args.file, "rt") as stream:
                records = json.load(stream)[f"{a}-{b}"]
        else:
            records = json.loads(args.file.read_text())
        for rec in records:verify_row(rec,solver)
    print(a,b,len(records),'complete',covered(a,b,records),flush=True)
