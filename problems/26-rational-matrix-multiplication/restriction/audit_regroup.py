"""Apply finite-field intersection bounds and filter forced rational subspaces."""
from pathlib import Path
import subprocess

from regroup import basis, load, oriented, spaces, reduce2, matrices
from pencil import catalogue


def evaluations(group,h):
    return [[sum(h[k]*w[4*k+j] for k in range(5)) for j in range(4)] for w in group]


def max_eval(group,family):
    if len(family)>2:
        return min(len(group),4)
    args = [family[0]]
    if len(family)==2:
        a,b=family
        args = [[x+t*y for x,y in zip(a,b)] for t in range(5)]
    return max(len(basis(evaluations(group,h))) for h in args)


def deficits(upper,surplus,index=0):
    if not surplus:
        yield upper
        return
    for j in range(index,len(upper)):
        if upper[j]:
            lower=upper.copy()
            lower[j]-=1
            yield from deficits(lower,surplus-1,j)


def check(ts,h,family,exe,budget):
    gs,penalty = spaces(ts,h,len(family))
    target = max(0,sum(map(len,gs))-penalty-budget)
    lines=[f'{len(gs)} {penalty}']
    for g in gs:
        lines.append(' '.join(map(str,[len(g),max_eval(g,family),*reduce2(g)])))
    data=subprocess.run([exe,str(budget)],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True)
    profiles = [tuple(map(int,l.split()[1])) for l in data.stdout.splitlines() if l.startswith('profile')]
    remaining = set()
    seen = set()
    for upper in profiles:
        for required in deficits(list(upper),sum(upper)-target):
            key=tuple(required)
            if key in seen:
                continue
            seen.add(key)
            forced=basis(v for g,d in zip(gs,required) if d==len(g) for v in g)
            if len(forced)>4 or max_eval(forced,family)<len(forced):
                continue
            # On K, evaluation is injective also after quotienting by E
            # and its evaluated image. Use its rank on S_g + E.
            possible = True
            e = len(forced)
            for g,d in zip(gs,required):
                if not d:
                    continue
                combined=basis(g+forced)
                inside=e+len(g)-len(combined)
                if d>inside+max_eval(combined,family)-e:
                    possible=False
                    break
            if not possible:
                continue
            remaining.add(key)
    return len(profiles),len(seen),remaining


def main(path,exe,budget):
    source=load(path)
    for side in (0,1):
        ts=oriented(source,side)
        patterns,_=catalogue(matrices(ts,5)[0])
        total=[0]*4
        for records in patterns.values():
            for h,family in records:
                p,n,remaining=check(ts,h,family,exe,budget)
                r=len(remaining)
                total=[x+y for x,y in zip(total,[1,p,n,r])]
                if r:
                    print('Remaining',side,len(family),h,r,flush=True)
        print(path.name,'side',side,'strata, profiles, loss allocations, remaining:',total,flush=True)


if __name__=='__main__':
    import sys
    main(Path(sys.argv[1]),sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 47)
