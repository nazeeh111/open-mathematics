"""Generate the ordinary SAT tests from the pinned paper and check text LRAT."""
import argparse
import hashlib
import importlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

def verify_sources(folder):
    for name,sha in {
        "logic.py":"0f009a43047bce96ff978a08db933650f514ca10bed19861154e1f56ec6ee662",
        "ribbon.py":"bdadf37d1c0c05140556de35a8d621748500ebb6fc8c3b191a85ec181bcd7a46",
    }.items():
        if hashlib.sha256((folder/name).read_bytes()).hexdigest()!=sha:
            raise ValueError("source mismatch "+name)

def formulas(r):
    for n in range(5,21):
        if n!=6:
            yield "cycle"+str(n),r.short(n)
    yield "local",r.local()
    for d in range(5,17):
        yield "step"+str(d),r.step(d)
    yield "outer",r.outer()

def write_cnf(f,p):
    if f.goals or not all(f.var[::2]) or len(f.var)%2 or f.cnf[-1]:
        raise ValueError("only global SAT with closed clauses is admitted")
    variables=len(f.var)//2
    clauses=f.cnf.count(0)
    with p.open('w') as out:
        print("p cnf",variables,clauses,file=out)
        start=0
        for i,x in enumerate(f.cnf):
            if abs(x)>variables:
                raise ValueError("bad literal")
            if not x:
                print(*f.cnf[start:i],0,file=out)
                start=i+1
    return variables,clauses

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('sources',type=Path)
    a.add_argument('--cadical',default='cadical')
    a.add_argument('--cxx',default='c++')
    a.add_argument('--keep',type=Path)
    a.add_argument('--only',nargs='*')
    args=a.parse_args()
    if not __debug__:
        raise RuntimeError("enable assertions")
    verify_sources(args.sources)
    sys.path.insert(0,str(args.sources.resolve()))
    r=importlib.import_module("ribbon")
    src=Path(__file__).with_name("rup.cpp")
    with tempfile.TemporaryDirectory(prefix="ribbon-",dir=Path.cwd()) as work:
        dest=Path(work)
        exe=dest/'rup'
        subprocess.run([args.cxx,'-O3','-std=c++17','-Wall','-Wextra','-Werror',src,'-o',exe],check=True)
        count=0
        for name,f in formulas(r):
            if args.only and name not in args.only:
                continue
            folder=args.keep or dest
            cnf,cert=[folder/(name+ext) for ext in (".cnf",".lrat")]
            variables,clauses=write_cnf(f,cnf)
            digest=hashlib.sha256(cnf.read_bytes()).hexdigest()
            result=subprocess.run([args.cadical,'--lrat','--no-binary',cnf,cert],
                                  capture_output=True,text=True)
            if result.returncode!=20 or 's UNSATISFIABLE' not in result.stdout.splitlines():
                raise RuntimeError((name,result.returncode,result.stderr[-300:],result.stdout[-150:]))
            n,prop=map(int,subprocess.check_output([exe,cnf,cert],text=True).split())
            print(json.dumps(dict(case=name,variables=variables,clauses=clauses,
                sha256=digest,additions=n,propagations=prop)),flush=True)
            count+=1
            if not args.keep:
                cnf.unlink()
                cert.unlink()
    if (not args.only and count!=29) or (args.only and count!=len(set(args.only))):
        raise ValueError("incomplete transcript")

if __name__=='__main__':
    main()
