"""Try rational lifts of surviving intersection counts on one fixed kernel line."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from audit_regroup import check,evaluations
from regroup import basis,load,oriented,spaces
from pencil import direction
from slack import witness
from section import section


def minimally_supported_vectors(space):
    if len(space)==1:
        return space
    return [tuple(sum(a*b for a,b in zip(c,col)) for col in zip(*space))
            for c in product((0,1,-1),repeat=len(space)) if next((x for x in c if x),0)==1]


def search_kernel(gs,need,h,e):
    if len(e)>4 or len(basis(evaluations(e,h)))<len(e):
        return None
    deficits=[d-len(g)-len(e)+len(basis(g+e)) for d,g in zip(need,gs)]
    if max(deficits)<=0:
        return e
    if max(deficits)>4-len(e):
        return None
    i=min((j for j,d in enumerate(deficits) if d>0),key=lambda j:len(gs[j]))
    for x in minimally_supported_vectors(gs[i]):
        more=basis((*e,x))
        if len(more)>len(e):
            result=search_kernel(gs,need,h,more)
            if result is not None:
                return result
    return None


def square(ts,h,e):
    augmented=ts+[[[0]*16,[0]*20,list(w)] for w in e]
    expanded=witness(augmented,h,range(len(ts),len(augmented)))
    groups={}
    for a,b,c in expanded:
        bb=direction(b)
        scale=next(x for x in b if x)
        mat=groups.setdefault(bb,[[0]*16 for _ in range(16)])
        for i,j in product(range(16),repeat=2):
            mat[i][j]+=scale*a[i]*c[j]
    terms=[]
    for bb,mat in groups.items():
        for j in range(16):
            i=next((i for i,row in enumerate(mat) if row[j]),None)
            if i is None: continue
            col=[r[j] for r in mat]
            line=[Fraction(x,col[i]) for x in mat[i]]
            terms.append([col,bb,line])
            mat=[[z-a*b for b,z in zip(line,r)] for a,r in zip(col,mat)]
    return terms


def main():
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=Path)
    p.add_argument('exe')
    p.add_argument('--side',type=int,required=True)
    p.add_argument('--line',type=Fraction,nargs=5,required=True)
    p.add_argument('--budget',type=int,default=51)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    ts=oriented(load(args.seed),args.side)
    h=direction(args.line)
    gs,_=spaces(ts,h)
    _,_,patterns=check(ts,h,(h,),args.exe,args.budget)
    linear_feasible=0
    for need in sorted(patterns):
        kernel=section(gs,need,h)
        if kernel is None:
            continue
        linear_feasible+=1
        if any(len(g)+len(kernel)-len(basis(g+kernel))<d for g,d in zip(gs,need)):
            forced=basis(v for g,d in zip(gs,need) if d==len(g) for v in g)
            kernel=search_kernel(gs,need,h,forced)
        if kernel is not None:
            terms=square(ts,h,kernel)
            assert len(terms)<=args.budget
            args.output.write_text(json.dumps(terms,default=str)+'\n')
            print('Achieved',len(terms),'slots, kernel constraints:',len(kernel))
            return
    print('Consistent section systems:',linear_feasible)
    print('No lift from',len(patterns),'surviving loss allocations')


if __name__=='__main__':
    main()
