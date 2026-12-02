"""Intersect balanced-cut bounds with a first-event and triple-cost bound."""
from functools import cache
from pathlib import Path
import runpy
import subprocess
import sys

here=Path(__file__).resolve().parent
balanced=runpy.run_path(str(here/'balanced-four.py'))
cross=runpy.run_path(str(here/'cross-cells.py'))


@cache
def raw_inputs():
    variants=cross['build']()
    payload='\n'.join(' '.join(map(str,raw)) for raw,*_ in variants)
    return variants,payload


def condition(f,rows):
    variants,payload=raw_inputs()
    triple=min(38,balanced['initial'](6,max(0,24-4*f)))
    data='\n'.join(' '.join(map(str,r)) for r in rows)+'\n'+payload
    output=subprocess.run([here/'missing-budget-first.local',str(triple),here/'six-exact.txt',
                           frontier_path,'first'],
                          input=data,text=True,check=True,capture_output=True).stdout.splitlines()
    tables=[{} for _ in range(49-8*f)]
    for (_,counts,cost,pattern),line in zip(variants,output,strict=True):
        vals=list(map(int,line.split()))
        assert len(vals)==49-cost
        for i,value in enumerate(vals[:max(0,len(tables)-cost)]):
            table=tables[cost+i]
            for key in cross['joint_orbit'](counts,pattern):
                table[key]=max(value,table.get(key,-1))
    return tables


if __name__=='__main__':
    frontier_path=here/(sys.argv[1] if len(sys.argv)>1 else 'six-cost-grid.txt')
    balanced['run'](condition)
