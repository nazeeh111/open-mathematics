"""Combine the certified side budgets with the no-repeat restriction across marked swaps."""
from functools import cache
from pathlib import Path
import runpy
import subprocess

here=Path(__file__).resolve().parent
sparse=runpy.run_path(str(here/'sparse-upper.py'))
joint=runpy.run_path(str(here/'paired-resources.py'))['resources']()
width3=sparse['WIDTH3']
initial=sparse['initial_bound']


@cache
def combine(left,right):
    if any((a,b) not in joint for a,b in zip(left,right)):
        return None
    return sparse['mixed_term'](left,right)


def cut_caps(raw,payload,rows):
    data='\n'.join(' '.join(map(str,r)) for r in rows)+'\n'+payload
    output=subprocess.run([here/'sparse-budget.local'],input=data,text=True,
                          check=True,capture_output=True).stdout.splitlines()
    tables=[{} for _ in range(49)]
    for (cost,counts,*_),line in zip(raw,output,strict=True):
        values=list(map(int,line.split()))
        assert len(values)==49-cost
        for extra,val in enumerate(values):
            t=tables[cost+extra]
            for v in sparse['orbit'](counts):
                t[v]=max(val,t.get(v,-1))
    caps=[]
    for limit in range(49):
        peak=0
        for w in range(limit//2+1):
            for left,a in tables[w].items():
                for right,b in tables[limit-w].items():
                    mixed=combine(left,right)
                    if mixed is not None:
                        peak=max(peak,16+a+b+mixed)
        caps.append(peak)
    return caps


def main():
    raw=list(sparse['cases']())
    payload='\n'.join(' '.join(map(str,[cost,*counts,*causes,*fresh,len(ideals),
                           *(x for pair in ideals for x in pair)]))
                      for cost,counts,ideals,causes,fresh in raw)
    rows=[[initial(n,w) for w in range(49)] for n in range(9)]
    while True:
        caps=cut_caps(raw,payload,rows)
        full=[min(initial(8,w),max(width3[w//2],caps[w-8] if w>=8 else 0))
              for w in range(57)]
        assert all(full[i]<=full[i+1] for i in range(56))
        if rows[8]==full[:49]:
            break
        assert all(a<=b for a,b in zip(full[:49],rows[8]))
        rows[8]=full[:49]
    print('stable pairs, width-four ceiling, global ceiling')
    for e in range(16,65):
        print(e,caps[e-16],full[e-8])


if __name__=='__main__':
    main()
