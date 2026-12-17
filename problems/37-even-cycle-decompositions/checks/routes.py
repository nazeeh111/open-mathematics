#!/usr/bin/env python3
"""Optional resumable production of port vectors on an already audited list."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
NAMES = ('port-search','port-replay')
BLOCK = 4096

def put(file,data):
    tmp = file.with_suffix(file.suffix+'.stage')
    tmp.write_bytes(data)
    tmp.replace(file)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('selected', type=Path, help='ordered graph6 output of sides')
    ap.add_argument('directory', type=Path, help='own checkpoint directory')
    a = ap.parse_args()
    data = a.selected.read_bytes()
    key = hashlib.sha256(data)
    key.update(Path(__file__).read_bytes())
    for name in NAMES:
        key.update((HERE / (name+'.cpp')).read_bytes())
    d = a.directory.resolve() / key.hexdigest()
    d.mkdir(exist_ok=True, parents=True)
    print('Using', d, flush=True)
    for name in NAMES:
        if not (d / name).exists():
            tmp = d / (name+'.stage')
            subprocess.run([os.environ.get('CXX','c++'),'-O3','-std=c++17',
                            HERE / (name+'.cpp'),'-o',tmp], check=True)
            tmp.replace(d / name)
    rows = data.splitlines(keepends=True)
    pieces = []
    for begin in range(0,len(rows),BLOCK):
        targets = b''.join(rows[begin:begin+BLOCK])
        job = d / ('block-%08d' % begin)
        ans = job.with_suffix('.bits')
        pieces.append(ans)
        if not ans.exists():
            put(job,targets)
            tmp = job.with_suffix('.pending')
            if not tmp.exists():
                out = subprocess.run([d/'port-search'],input=targets,
                                     stdout=subprocess.PIPE,check=True)
                put(tmp,out.stdout)
            subprocess.run([d/'port-replay',job,tmp],check=True)
            tmp.replace(ans)
            print('Verified', begin+targets.count(b'\n'), 'of',len(rows),flush=True)
    answer = d / 'routes.txt'
    put(answer,b''.join(p.read_bytes() for p in pieces))
    print(answer,flush=True)

if __name__=='__main__':
    main()
