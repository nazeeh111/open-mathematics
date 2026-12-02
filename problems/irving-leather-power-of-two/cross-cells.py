"""Preserve original women's unit labels and cells exhausted on the opposite side."""
from functools import cache
from itertools import permutations
from pathlib import Path
import runpy
import subprocess

here=Path(__file__).resolve().parent
core=runpy.run_path(str(here/'missing-factor.py'))
sparse=core['sparse']
initial=core['initial']
width3=core['width3']
pairs=sparse['PAIR_MASKS']
perms=list(permutations(range(4)))
patterns=[0]+[1<<i for i in range(6)]+[(1<<i)|(1<<j) for i,j in enumerate(sparse['COMPLEMENT']) if i<j]


@cache
def joint_orbit(counts, pattern):
    result=set()
    for pi in perms:
        idx=[pairs.index(sum(1<<pi[k] for k in range(4) if mask>>k&1)) for mask in pairs]
        result.add((tuple(counts[i] for i in idx),sum(1<<i for i,j in enumerate(idx) if pattern>>j&1)))
    return result


def build():
    variants=[]
    for cost,counts,ideals,causes,fresh in sparse['cases']():
        own=[i//2 for i in range(8)]
        origin=[]
        for i,d in enumerate(causes):
            part=d & ~(1<<own[i])
            origin.append(part.bit_length()-1 if part else own[i])
        for pat in patterns:
            if any(pat>>i&1 and counts[i] for i in range(6)):
                continue
            avail=fresh[:]
            for i in range(8):
                for j in range(8):
                    a,b=own[i],origin[j]
                    if a==b or pat>>pairs.index((1<<a)|(1<<b))&1:
                        avail[i] &= ~(1<<j)
            raw=(cost,*counts,*causes,*avail,len(ideals),*(x for pair in ideals for x in pair))
            variants.append((raw,counts,cost,pat))
    return variants


@cache
def exhausted(counts):
    return sum(1<<i for i,c in enumerate(counts) if c==6)


def run():
    variants=build()
    payload='\n'.join(' '.join(map(str,raw)) for raw,*_ in variants)
    child=[1]*57
    print('prefix and opposite-cell cases',len(variants),flush=True)
    for f in reversed(range(8)):
        parent_max=8*(7-f)
        caps=[0]*max(0,parent_max-7)
        if caps:
            rows=[]
            for m in range(8):
                cmax=max(0,m*(m-1)-(f+1)*max(0,2*m-8))
                rows.append([initial(m,min(c,cmax)) for c in range(49)])
            rows.append(child[:49])
            triple_cap=min(38,initial(6,max(0,24-4*f)))
            data='\n'.join(' '.join(map(str,r)) for r in rows)+'\n'+payload
            out=subprocess.run([here/'missing-budget.local',str(triple_cap),here/'six-exact.txt'],
                               input=data,text=True,check=True,capture_output=True).stdout.splitlines()
            tables=[{} for _ in caps]
            for (_,counts,cost,pat),line in zip(variants,out,strict=True):
                vals=list(map(int,line.split()))
                assert len(vals)==49-cost
                for extra,val in enumerate(vals[:max(0,len(tables)-cost)]):
                    t=tables[cost+extra]
                    for key in joint_orbit(counts,pat):
                        t[key]=max(val,t.get(key,-1))
            for limit in range(len(caps)):
                for w in range(limit//2+1):
                    a,b=tables[w],tables[limit-w]
                    lefts=[v for (v,p) in a if p==0]
                    rights=[v for (v,p) in b if p==0]
                    for l in lefts:
                        for r in rights:
                            if core['missing_room'](l,r)<4*f:
                                continue
                            x=a.get((l,exhausted(r)))
                            y=b.get((r,exhausted(l)))
                            if x is None or y is None:
                                continue
                            caps[limit]=max(caps[limit],16+x+y+sparse['mixed_term'](l,r))
        bounds=[min(initial(8,c),max(width3[c//2],caps[c-8] if c>=8 else 0))
                for c in range(parent_max+1)]
        assert all(x<=y for x,y in zip(bounds,bounds[1:]))
        child=bounds+[bounds[-1]]*(56-parent_max)
        print('missing',f,'upper',bounds[-1],flush=True)
        if f==0:
            for c,bound in enumerate(bounds):
                print(c+8,caps[c-8] if c>=8 else 0,bound)


if __name__=='__main__':
    run()
