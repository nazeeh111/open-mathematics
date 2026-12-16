"""Validate both complete arithmetic-progression records and exact counts.

By default reread the archived records. --rebuild FOLDER compiles and
executes the two searches in a separate folder. The searches take much
longer than receipt validation. Never pass an existing evidence folder
to --rebuild.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import gcd
from pathlib import Path
import argparse
import json
import subprocess

from residue_checks import gcd as binary_gcd
from rounding import count, multiplicity

if not __debug__:
    raise RuntimeError("verification requires assertions enabled")

ROOT=Path(__file__).resolve().parent
ARCHIVE=ROOT/'certified'
PROGRAMS=['classes','slopes']
FILES=['classes.cpp','rounded.cpp','extension.cpp','rounding.py',
       'residue_checks.py','nine_checks.py','determinant_checks.py']
RANGES={0:list(range(5,42,4)),
        1:[i for i in range(7,232,2) if all(i%p for p in range(3,i+1,4))],
        2:[i for i in range(233,256,2) if all(i%p for p in range(3,i+1,4))]}


def vertical(m,d,l,h):
    """Parity at the column index. A period of 2d has even multiplicities
    for all complete classes. The fixed class alone is treated separately."""
    r=d//2
    if r>=128:
        return True
    F=(h%2)<<(r if l%2 else 0)
    for s in range(2*m%(2*d)):
        a=((2*(s-m)+1)*l)%(2*d)
        if 0<a<d:
            F^=1<<(a//2)
    assert F.bit_count()%2
    F//=F&-F
    T=int(bin(F)[2:][::-1],2)
    return binary_gcd(F,T)==1


def totals(m,mode):
    raw=passed=0
    for d in range(3,2*m,2):
        if mode and (d<(9 if mode==1 else 11) or d==2*m-1 or not m%d):
            continue
        h=multiplicity(m,d)
        for l in range(1,(d+1)//2):
            if (mode and l==1) or (d,l)==(2*m-1,m-1) or gcd(l,d)>1:
                continue
            raw+=(1<<h)-1
            if vertical(m,d,l,h):
                passed+=(1<<h)-1
    if not mode:
        assert count(m)==raw
    return raw,passed


def read(folder,program,mode):
    records=[]
    yes=[]
    for row in (folder/f'{program}-{mode}.txt').read_text().splitlines():
        label,*data=row.split()
        if label=='hit':
            yes.append(tuple(map(int,data)))
            continue
        assert label==program
        m,flag,raw,vertical_count,individual,hits=map(int,data)
        assert flag==mode and raw>=vertical_count>=individual>=hits>=0
        records.append((m,raw,vertical_count,individual,hits))
    assert [r[0] for r in records]==RANGES[mode]
    assert Counter(x[0] for x in yes)==Counter({r[0]:r[-1] for r in records if r[-1]})
    assert sorted(yes)==([(5,3,1,1),(5,3,1,2)] if mode==0 else [])
    return records


def receipt(folder):
    hashes={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in FILES}
    rows=[]
    for mode in RANGES:
        for name in PROGRAMS:
            p=f'{name}-{mode}.txt'
            hashes[p]=sha256((folder/p).read_bytes()).hexdigest()
        aa,bb=(read(folder,name,mode) for name in PROGRAMS)
        for a,b in zip(aa,bb,strict=True):
            assert a[:3]==b[:3] and a[-1]==b[-1]
            m,raw,col,u,hits=a
            assert (raw,col)==totals(m,mode)
            rows.append(dict(m=m,mode=mode,raw=raw,columns=col,
                             incidence=u,inverse=b[3],hits=hits))
    totals_by_test={key:sum(t[key] for t in rows if t['mode'])
                    for key in ['raw','columns','incidence','inverse','hits']}
    return dict(sha256=hashes,records=rows,totals=totals_by_test)


def rebuild(folder,compiler,jobs):
    folder.mkdir(parents=True,exist_ok=False)
    tasks=[]
    for mode in RANGES:
        for name,src in zip(PROGRAMS,['classes.cpp','rounded.cpp']):
            exe=folder/(name if mode<2 else name+'-extra')
            if mode!=1:
                flags=['-std=c++17','-O3','-Wall','-Wextra','-Werror']
                if mode==2:
                    if name=='slopes':
                        flags+=['-DROUNDING']
                    src='extension.cpp'
                subprocess.run([compiler,*flags,str(ROOT/src),'-o',str(exe)],check=True)
            args=[str(mode)] if mode<2 else []
            for m in RANGES[mode]:
                tasks.append((name,mode,m,exe,args))
    def single(task):
        name,mode,m,exe,args=task
        out=subprocess.check_output([str(exe),*args,str(m)])
        (folder/f'{name}-{mode}-{m}.part').write_bytes(out)
        print(out.decode().strip(),flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(single,sorted(tasks,key=lambda t:-t[2])))
    for mode,ms in RANGES.items():
        for name in PROGRAMS:
            lines=[(folder/f'{name}-{mode}-{m}.part').read_bytes() for m in ms]
            (folder/f'{name}-{mode}.txt').write_bytes(b''.join(lines))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuild',type=Path)
    parser.add_argument('--compiler',default='c++')
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--publish',action='store_true')
    args=parser.parse_args()
    folder=ARCHIVE
    if args.rebuild:
        assert not args.publish
        folder=args.rebuild.resolve()
        rebuild(folder,args.compiler,args.jobs)
    result=receipt(folder)
    blob=json.dumps(result,sort_keys=True,indent=2)+'\n'
    path=ARCHIVE/'rounding.json'
    if args.rebuild:
        (folder/'rounding.json').write_text(blob)
    if args.publish:
        path.write_text(blob)
    else:
        assert path.read_text()==blob
    print('verified',len(RANGES[1])+len(RANGES[2]),'half-lengths',result['totals'])


if __name__=='__main__':
    main()
