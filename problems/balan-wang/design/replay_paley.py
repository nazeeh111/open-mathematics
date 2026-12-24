"""Build the C++ checkers and replay the p=29,37 compressed Paley calculations.

Requires a C++17 compiler with signed __int128. All temporary files are in
the specified work directory. Use --scan to regenerate representatives from
scratch or resume an interrupted scan. Verification never trusts the scan.
"""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parents[1]
PALEY=ROOT/'certificates/paley'


def contents(p):
    if p==37:
        return gzip.decompress((PALEY/'representatives37.txt.gz').read_bytes())
    masks=json.loads((PALEY/f'p{p}.json').read_text())['representatives']
    return ''.join(str(s)+'\n' for s in masks).encode('ascii')


def replay(p,folder,keep=32,scan=False,compiler='c++'):
    folder=folder.resolve()
    folder.mkdir(exist_ok=True,parents=True)
    for name in ('projective','cross'):
        subprocess.run([compiler,'-std=c++17','-Wall','-Wextra','-O3',
                        str(ROOT/'design'/(name+'.cpp')),'-o',str(folder/name)],check=True)
    data=contents(p)
    masks=folder/f'p{p}.txt'
    if masks.exists() and masks.read_bytes()!=data:
        raise ValueError('different stored representative data, choose a fresh directory')
    if not masks.exists():
        masks.write_bytes(data)
    if scan:
        state=folder/f'scan{p}.txt'
        subprocess.run([str(folder/'projective'),str(p),'scan',str(state)],check=True)
        if sorted(map(int,state.read_bytes().split()))!=list(map(int,data.split())):
            raise ArithmeticError('regenerated list differs')
    subprocess.run([sys.executable,'-B','-O',str(ROOT/'design/shortlist.py'),str(p),
                    str(masks),str(PALEY/f'screen{p}.json'),
                    '--projective',str(folder/'projective'),'--cross',str(folder/'cross'),
                    '--keep',str(keep)],check=True)


if __name__=='__main__':
    q=argparse.ArgumentParser(description=__doc__)
    q.add_argument('primes',nargs='+',type=int,choices=[29,37])
    q.add_argument('--dir',type=Path,default=Path('.runs/paley'))
    q.add_argument('--keep',type=int,default=32)
    q.add_argument('--scan',action='store_true')
    q.add_argument('--compiler',default=os.environ.get('CXX','c++'))
    args=q.parse_args()
    for p in args.primes:
        replay(p,args.dir,args.keep,args.scan,args.compiler)
