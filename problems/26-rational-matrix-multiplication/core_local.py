"""Rebuild the subset tests on the sixteen-slot DPS core."""
import argparse
from itertools import combinations
from pathlib import Path
import sys
from core_construct import SLOTS
from ten_verify import ROOT, run
import os

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--size',type=int,choices=range(11,15))
    args=parser.parse_args()
    build=ROOT/'.ten-build'
    build.mkdir(exist_ok=True)
    scan=build/'exterior-scan'
    run(os.environ.get('CXX','c++'),'-O3','-std=c++17','exterior_scan.cpp','-o',scan)
    seed='baseline48.json'
    import subprocess
    payload=run(sys.executable,'exterior_input.py',seed,stdout=subprocess.PIPE).stdout
    for size in [args.size] if args.size else range(11,15):
        directory=build/f'core-{size}'
        directory.mkdir(exist_ok=True)
        supports=directory/'supports.txt'
        hard=ROOT/f'core-surv-{size}.local.txt'
        with supports.open('w') as out:
            for s in combinations([i-1 for i in SLOTS],size):
                print(*s,file=out)
        with hard.open('wb') as out:
            run(scan,str(size),'9',supports,input=payload,stdout=out)
        run(sys.executable,'eight_certify.py',seed,hard,'--size',str(size),'--label',f'core-{size}')
        remaining=ROOT/f'{size}-core-{size}-survivors.local.txt'
        with remaining.open() as f:
            count=sum(1 for _ in f)
        assert count=={11:0,12:4,13:16,14:24}[size]
        if count:
            run(sys.executable,'higher_certify.py',seed,remaining,'--size',str(size),'--label',f'core{size}','--trials','24')
            proof=run(sys.executable,'deformation/substitute_local.py',seed,remaining,'--trials','3',
                      stdout=subprocess.PIPE,text=True).stdout
            print(proof,end='')
            if size==12:
                assert proof.count('Certified 12')==4

if __name__=='__main__':
    main()
