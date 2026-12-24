"""Check lower bounds quickly using a one-sided fixed-point Schur recursion.

No numerical linear algebra, NumPy or floating point is used. Failed or
unresolved leaves are checked over the original integers. A C++17 compiler
with __int128 is required for the acceleration only.
"""
import argparse
from itertools import combinations
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile
from certify import check_format,positive_definite,require,shifted


def build(directory,compiler=None,*,sanitize=False):
    directory=Path(directory).resolve()
    directory.mkdir(exist_ok=True,parents=True)
    binary=directory/'schur'
    flags=['-std=c++17','-O3','-Wall','-Wextra']
    if sanitize:
        flags+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    subprocess.run([compiler or os.environ.get('CXX','c++'),*flags,
                    str(Path(__file__).with_name('schur.cpp')),'-o',str(binary)],check=True)
    return binary


def restrict(h,basis):
    return [[h[i][j] for j in basis] for i in basis]


def count_lower(h,m,exe,bits=60):
    n=len(h)
    require(2<=m<=n<=40 and 4<=bits<=60,'matrix dimensions or precision')
    require(all(len(row)==n for row in h),'matrix shape')
    require(all(type(x) is int and x==h[j][i] for i,row in enumerate(h)
                for j,x in enumerate(row)),'integer symmetry')
    require(all(h[i][i]>0 for i in range(n)),'invalid lower bound on a row')
    b=1<<bits
    w=[math.isqrt(h[i][i])+1 for i in range(n)]
    # Diagonal congruence preserves positive definiteness. A symmetric
    # matrix of errors <1 entrywise has norm <=n.
    packed=[b*h[i][j]//(w[i]*w[j])-(n if i==j else 0)
            for i in range(n) for j in range(i+1)]
    if max(map(abs,packed))>1<<60:
        raise ValueError('a two by two submatrix precludes the lower bound')
    report=subprocess.run([str(exe)],text=True,capture_output=True,
                          input=' '.join(map(str,[n,m,*packed]))+'\n')
    if report.returncode:
        raise ArithmeticError(report.stderr.strip() or 'Schur check failed')
    lines=report.stdout.splitlines()
    require(bool(lines),'empty report')
    end,passed,unknown=lines[-1].split()
    passed,unknown=int(passed),int(unknown)
    require(end=='done' and passed>=0 and 0<=unknown<=10000 and
            passed+unknown==math.comb(n,m),'incomplete count')
    retried=set()
    for line in lines[:-1]:
        tag,value=line.split()
        mask=int(value)
        require(tag=='check' and 0<mask<1<<n,'inconclusive prefix')
        prefix=tuple(i for i in range(n) if (mask>>i)&1)
        require(1<=len(prefix)<=m and n-prefix[-1]-1>=m-len(prefix),'prefix size')
        for tail in combinations(range(prefix[-1]+1,n),m-len(prefix)):
            rows=prefix+tail
            require(rows not in retried,'duplicate retry')
            require(positive_definite(restrict(h,rows)),f'lower bound failed on {rows}')
            retried.add(rows)
    require(len(retried)==unknown,'retry count')
    return passed+unknown,unknown


def verify(r,exe):
    if r['format']=='bw-direction-v1':
        x,m,w,a,b,d=check_format(r)
        require(not positive_definite(shifted([x[i] for i in w],b,d)),
                'upper witness is positive definite')
        h=shifted(x,a,d)
    elif r['format']=='bw-balanced-v1':
        from check_balance import conditions
        h,m=conditions(r)
        a,b,d=r['lo'],r['hi'],r['den']
    else:
        raise ValueError('unsupported format')
    count,retries=count_lower(h,m,exe)
    return f'm={m}  {a}/{d} < omega <= {b}/{d}  {count} bases  {retries} exact retries'


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files',nargs='+',type=Path)
    parser.add_argument('--compiler')
    parser.add_argument('--sanitize',action='store_true',help='enable undefined behavior checks')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe=build(tmp,args.compiler,sanitize=args.sanitize)
        for path in args.files:
            print(path,verify(json.loads(path.read_text()),exe),flush=True)
