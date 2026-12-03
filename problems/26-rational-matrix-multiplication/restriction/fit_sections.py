"""Resolve point-stratum profiles by exact section constraints; verify any witness."""
import argparse
import json
from pathlib import Path
from audit_regroup import check
from pencil import catalogue
from regroup import basis,load,matrices,oriented,spaces
from section import section
from realize_regroup import search_kernel,square
from verify import verify


def main(path,exe,budget,out):
    for side in (0,1):
        ts=oriented(load(path),side)
        strata,_=catalogue(matrices(ts,5)[0])
        counts=[0]*6
        for records in strata.values():
            for h,family in records:
                p,n,remaining=check(ts,h,family,exe,budget)
                counts[0]+=1
                counts[1]+=p
                counts[2]+=n
                counts[3]+=len(remaining)
                gs,_=spaces(ts,h)
                for need in sorted(remaining):
                    if len(family)!=1:
                        counts[5]+=1
                        continue
                    k=section(gs,need,h)
                    if k is None:
                        continue
                    counts[4]+=1
                    if any(len(g)+len(k)-len(basis(g+k))<d for g,d in zip(gs,need)):
                        forced=basis(v for g,d in zip(gs,need) if d==len(g) for v in g)
                        k=search_kernel(gs,need,h,forced)
                    if k is not None:
                        scheme=square(ts,h,k)
                        assert len(scheme)<=budget
                        out.write_text(json.dumps(scheme,default=str)+'\n')
                        verify(out,budget)
                        print('Hit',side,h,'rank',len(scheme),flush=True)
                        return
        print(path.name,'side',side,'strata/profiles/allocations/after forced tests/consistent sections/nonpoint:',counts,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=Path)
    p.add_argument('exe')
    p.add_argument('budget',type=int)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    main(a.seed,a.exe,a.budget,a.output)
