"""Combine a just-recomputed integer cross-block screen with exact spectral tests.

Invoke the program with the trusted C++ executables compiled from these sources.
The files it accepts are masks and brackets, never precalculated screening claims.
"""
import argparse
from pathlib import Path
import json
import subprocess
from math import comb
from check_paley import require, prime, charpoly, below, seidel
from paley import propose


def screened(p,masks,projective,cross,keep):
    prime(p)
    require(0<keep<=1000000,'keep')
    count=comb(p+1,(p+1)//2)
    original=masks.read_bytes()
    check=subprocess.check_output([str(projective.resolve()),str(p),'check',str(masks)],text=True)
    data=subprocess.check_output([str(cross.resolve()),str(p),str(masks),str(keep)],text=True)
    require(original==masks.read_bytes(),'mask file changed during replay')
    lines=data.strip().splitlines()
    q,n,r=map(int,lines[0].split())
    require(check.strip()==f'{p} {n} orbits, mass {count} / {count}','coverage report')
    require(p==q and keep==r and len(lines)==1+min(n,keep+1),'screen header')
    entries=[tuple(map(int,line.split())) for line in lines[1:]]
    require(all(num>0 and den>0 for _,num,den in entries),'nonpositive screen bound')
    require(all(x*v<=y*u for (_,x,y),(_,u,v) in zip(entries,entries[1:])), 'ordering')
    return n,[s for s,_,_ in entries[:keep]],entries[keep:]


def test(r,n,active,others):
    p,lo,hi,d,w=(r[k] for k in ('p','lo','hi','den','witness'))
    prime(p)
    require(r['format']=='bw-screen-v1' and type(r['orbits']) is int and r['orbits']==n,
            'bracket format')
    require(all(type(t) is int for t in (lo,hi,d,w)) and 0<lo<hi<d, 'precision')
    require(all(num*d*d>den*lo*lo for _,num,den in others),
            'screen is inconclusive, increase --keep')
    c=seidel(p)
    require(w in active and not below(charpoly(w,p,c),hi,d,p,True),'bad upper witness')
    for s in active:
        require(below(charpoly(s,p,c),lo,d,p),'shortlisted lower test failed')
    return f'p={p}  {lo}/{d} < omega <= {hi}/{d}   orbits={n}  refined={len(active)}'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('p',type=int)
    parser.add_argument('masks',type=Path)
    parser.add_argument('bracket',type=Path)
    parser.add_argument('--projective',type=Path,default=Path('projective'))
    parser.add_argument('--cross',type=Path,default=Path('cross'))
    parser.add_argument('--keep',type=int,default=32)
    parser.add_argument('--propose',action='store_true')
    args=parser.parse_args()
    n,active,others=screened(args.p,args.masks,args.projective,args.cross,args.keep)
    if args.propose:
        r=propose(args.p,active,12)
        r.pop('representatives')
        r.update(format='bw-screen-v1',orbits=n)
        message=test(r,n,active,others)
        if args.bracket.exists():
            require(json.loads(args.bracket.read_text())==r,'existing bracket differs')
        else:
            args.bracket.write_text(json.dumps(r,indent=2)+'\n')
    else:
        r=json.loads(args.bracket.read_text())
        require(r['p']==args.p,'mismatched prime')
        message=test(r,n,active,others)
    print(message,flush=True)
