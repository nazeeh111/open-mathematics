"""Check the 29 ribbon derivations from scratch without a SAT solver.

The Python checker reads the clauses directly from the published formula
generator. With --both a second checker reads normalized DIMACS and LRAT.
"""
import argparse
import hashlib
import importlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zipfile

from prune import records
from ribbon_check import formulas, verify_sources, write_cnf

HERE = Path(__file__).resolve().parent


def check(value,message):
    if not value:
        raise ValueError(message)


def unit_check(f,stream):
    """Each proposed clause follows by propagating the negation to a conflict."""
    n=len(f.var)//2
    db=[None]
    start=0
    for i,lit in enumerate(f.cnf):
        if lit==0:
            db.append(tuple(f.cnf[start:i]))
            start=i+1
    check(start==len(f.cnf), 'unterminated input clause')
    original=len(db)
    final=False
    propagations=0
    for line in stream:
        check(not final, 'extra lines after empty clause')
        row=list(map(int,line.split()))
        index=len(db)
        check(row and row[0]==index and row[-1]==0, 'unexpected clause number')
        pos=row.index(0)
        clause=row[1:pos]
        reasons=row[pos+1:-1]
        check(all(0<abs(x)<=n for x in clause),'out of range literal')
        check(all(0<h<index for h in reasons),'bad reason')
        false=set(clause)
        conflict=any(-x in false for x in clause)
        for h in reasons:
            if conflict:
                break
            live=set(db[h]).difference(false)
            propagations+=1
            if not live:
                conflict=True
                break
            check(len(live)==1,'non-unit reason for '+str(index))
            false.add(-live.pop())
        check(conflict,'no conflict for '+str(index))
        db.append(tuple(clause))
        final=not clause
    check(final,'missing empty clause')
    return len(db)-original,propagations


def extract(d):
    sys.path.insert(0,str(HERE.parent))
    from replay import read_archive, PAPER
    files=read_archive()
    for name in ('logic.py','ribbon.py'):
        (d/name).write_bytes(files[PAPER+name])
    verify_sources(d)
    sys.path.insert(0,str(d))
    return importlib.import_module('ribbon')


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--both',action='store_true',help='also use the independent C++17 checker')
    a.add_argument('--proofs',type=Path,default=HERE/'ribbon-proofs.zip')
    a.add_argument('--only',nargs='+',help='select one or more case names')
    args=a.parse_args()
    if not __debug__:
        raise RuntimeError('enable Python assertions')
    cases={r['case']:r for r in records()}
    check(len(cases)==29,'incomplete record')
    requested=set(args.only) if args.only else set(cases)
    check(requested<=cases.keys(),'unknown case')
    with tempfile.TemporaryDirectory(dir=Path.cwd(),prefix='unit-check-') as scratch:
        d=Path(scratch)
        r=extract(d)
        solver=d/'rup'
        if args.both:
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17','-Wall','-Wextra',
                          '-Werror',HERE/'rup.cpp','-o',solver],check=True)
        with zipfile.ZipFile(args.proofs) as z:
            check(len(z.namelist())==29 and set(z.namelist())=={s+'.lrat' for s in cases},
                  'unexpected archive members')
            seen=set()
            inputs=steps=propagations=0
            for name,f in formulas(r):
                if name not in requested:
                    continue
                check(name not in seen,name)
                seen.add(name)
                record=cases[name]
                cnf=d/'problem.cnf'
                count,number=write_cnf(f,cnf)
                check((count,number)==(record['variables'],record['clauses']),name)
                check(hashlib.sha256(cnf.read_bytes()).hexdigest()==record['sha256'],name+' hash')
                with z.open(name+'.lrat') as stream:
                    additions,hints=unit_check(f,stream)
                if args.both:
                    path=d/'proof.lrat'
                    path.write_bytes(z.read(name+'.lrat'))
                    got=subprocess.check_output([solver,cnf,path],text=True)
                    check(tuple(map(int,got.split()))==(additions,hints),name+' recheck')
                inputs+=number
                steps+=additions
                propagations+=hints
                print(name, additions, hints, flush=True)
            check(seen==requested,'incomplete verification')
            print(len(seen),'proofs,',inputs,'clauses,',steps,'additions,',propagations,'propagations')


if __name__=='__main__':
    main()
