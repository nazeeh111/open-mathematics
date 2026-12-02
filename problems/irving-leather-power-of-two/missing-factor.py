"""Track inherited missing perfect matchings in the four-swap recurrence."""
from functools import cache
from pathlib import Path
import runpy
import subprocess

here=Path(__file__).resolve().parent
sparse=runpy.run_path(str(here/'sparse-upper.py'))
pair_cost=runpy.run_path(str(here/'paired-resources.py'))['resources']()
initial=sparse['initial_bound']
width3=[min(268,b) for b in sparse['WIDTH3']]
complement=sparse['COMPLEMENT']


@cache
def missing_room(left,right):
    required=[pair_cost.get((a,b),9) for a,b in zip(left,right)]
    if max(required)>8:
        return -1
    return sum(8-max(required[i],required[j]) for i,j in enumerate(complement) if i<j)


def run(extra_args=()):
    raw=list(sparse['cases']())
    payload='\n'.join(' '.join(map(str,[cost,*counts,*causes,*fresh,len(ideals),
                           *(x for pair in ideals for x in pair)]))
                      for cost,counts,ideals,causes,fresh in raw)
    child=[1]*57
    for f in reversed(range(8)):
        parent_max=8*(7-f)
        caps=[0]*max(0,parent_max-7)
        if caps:
            rows=[]
            for m in range(8):
                max_cost=max(0,m*(m-1)-(f+1)*max(0,2*m-8))
                rows.append([initial(m,min(c,max_cost)) for c in range(49)])
            rows.append(child[:49])
            triple_cap=min(38,initial(6,min(24,max(0,24-4*f))))
            data='\n'.join(' '.join(map(str,r)) for r in rows)+'\n'+payload
            out=subprocess.run([here/'missing-budget.local',str(triple_cap),here/'six-exact.txt',*extra_args],input=data,
                               text=True,check=True,capture_output=True).stdout.splitlines()
            tables=[{} for _ in caps]
            for (cost,counts,*_),line in zip(raw,out,strict=True):
                vals=list(map(int,line.split()))
                assert len(vals)==49-cost
                for extra,value in enumerate(vals[:max(0,len(tables)-cost)]):
                    table=tables[cost+extra]
                    for moved in sparse['orbit'](counts):
                        table[moved]=max(value,table.get(moved,-1))
            for limit in range(len(caps)):
                for w in range(limit//2+1):
                    for l,a in tables[w].items():
                        for r,b in tables[limit-w].items():
                            if missing_room(l,r)>=4*f:
                                caps[limit]=max(caps[limit],16+a+b+sparse['mixed_term'](l,r))
        bounds=[min(initial(8,c),max(width3[c//2],caps[c-8] if c>=8 else 0))
                for c in range(parent_max+1)]
        assert all(x<=y for x,y in zip(bounds,bounds[1:]))
        child=bounds+[bounds[-1]]*(56-parent_max)
        print('missing factors',f,'maximum cost',parent_max,'upper',bounds[-1],flush=True)
        if f==0:
            for c,bound in enumerate(bounds):
                print(c+8,caps[c-8] if c>=8 else 0,bound)


if __name__=='__main__':
    run()
