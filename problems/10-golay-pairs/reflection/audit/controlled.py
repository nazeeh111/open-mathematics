"""Compare all five C++ programs with elimination on the individual ordinary lags."""
from direct import allsupports
from pathlib import Path
import tempfile, subprocess, math, os

root=Path(__file__).resolve().parents[1]
src={'series':'series.cpp','minor':'minor.cpp','split':'audit/split.cc',
     'aligned':'audit/aligned.cc','offset':'audit/offset.cc'}


def word(n,sites):
    return ''.join('1' if i in sites else '0' for i in range(n))

def observed(m):
    n=2*m
    expect={name:{2:[],4:[],6:[],3:[],5:[]} for name in src}
    for A,B,s,t,L in allsupports(m):
        U=word(n,A|{x+s for x in B})
        V=word(n,A|{n-1-s-x for x in B})
        W=A^B^{L-x for x in A}^{L-x for x in B}
        if s<t and len(W) in (2,4,6):
            x=f'hit {m} {s} {t} {L} {min(W)} {len(W)} {U} {V}'
            for name in ('minor','split'):
                expect[name][len(W)].append(x)
        for h in range(-L,L+1):
            p=A^{x+h for x in B}
            if len(p) in (3,5) and len(p)<m:
                x=f'hit {m} {len(p)} {s} {t} {L} {h} {max(p)-min(p)} {U} {V}'
                for name in ('series','aligned' if h==0 else 'offset'):
                    expect[name][len(p)].append(x)
    return expect

def count(m,kind,k):
    n=2*m
    D=3*m+k-2
    if kind in ('minor','split'):
        return sum(math.comb(max((n-2-s-t)//2-1,0),k//2) for t in range(2,m+1) for s in range(1,t) if n-1-s-t>=(m-1)//2)
    if kind=='series':
        return sum(math.comb(D+1-t,k-1) for t in range(1,m))
    if kind=='aligned':
        return sum(math.comb(n-4-t,k-1) for t in range(1,m))
    return (math.comb(D,k-1)+math.comb(D//2,(k-1)//2))//2

if __name__=='__main__':
    tests={m:observed(m) for m in (5,9,13,17)}
    print('Ordinary lag equations solved',flush=True)
    with tempfile.TemporaryDirectory() as td:
        for kind,source in src.items():
            exe=Path(td)/kind
            subprocess.run([os.environ.get('CXX','c++'),'-std=c++17','-O1',str(root/source),'-o',str(exe)],check=True)
            print(kind,'compiled',flush=True)
            for m,expect in tests.items():
                for k in ((2,4,6) if kind in ('minor','split') else (3,5)):
                    if k>=m and kind not in ('minor','split'): continue
                    args=[m,k]
                    if kind not in ('minor','split'): args+=[1,2*m-4 if kind=='aligned' else 3*m+k-2]
                    output=subprocess.run([exe,*map(str,args)],capture_output=True,text=True,check=True)
                    *hits,last=output.stdout.splitlines()
                    assert sorted(hits)==sorted(expect[kind][k]),(kind,m,k,hits,expect[kind][k])
                    assert int(last.split()[1])==count(m,kind,k), (kind,m,k,last,count(m,kind,k))
                    print(kind,m,k,'matches',len(hits),last,flush=True)
    print('All records match the direct lag test',flush=True)
