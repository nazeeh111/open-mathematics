"""Compare the scalar row equations with production programs on small ranges."""

if not __debug__:
    raise RuntimeError('verification requires Python assertions, run without -O')

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess

def compare(binary,control,sw,a,top,lo,hi):
    def run(exe,params):
        p=subprocess.run([str(exe.resolve()),*map(str,params)],capture_output=True,check=True)
        lines=sorted(p.stdout.splitlines())
        return list(map(int,p.stderr.split()[:7])),lines
    direct=run(control,[sw,a,top,lo,hi,int(a==4)])
    grouped=run(binary,[sw,a,lo,hi,1])
    assert direct==grouped,(direct[0],grouped[0],len(direct[1]),len(grouped[1]))
    stats,lines=grouped
    print(*stats,len(lines),sha256(b'\n'.join(lines)).hexdigest(),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('control',type=Path)
    cli.add_argument('mixed',type=Path)
    cli.add_argument('fourth',type=Path)
    cli.add_argument('--part',choices=('all','mixed','fourth'),default='all')
    args=cli.parse_args()
    for a,top,binfile,key in [(3,34,args.mixed,'mixed'),(4,32,args.fourth,'fourth')]:
        if args.part not in ('all',key):continue
        for sw in (0,1):
            for start,size in [(0,4096),(45124098,4096),(2**top-8192,8192),
                               ((0xa51c29f3*(sw+1))%(2**top-16384),16384)]:
                compare(binfile,args.control,sw,a,top,start,start+size)
