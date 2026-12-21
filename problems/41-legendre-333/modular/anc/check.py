"""Run the exact tests for modular periodic autocorrelations. Python 3.10+ and C++17."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import shutil
import subprocess
import sys

from cosines import table

if not __debug__:
    raise SystemExit('Assertions are required.')

HERE = Path(__file__).resolve().parent
RUNS = (
    (1, 36, 26, 38198608, 832),
    (73, 21, 16, 1946633994, 63026),
    (10, 18, 16, 4621778, 88),
    (121, 27, 17, 1444, 1444),
    (211, 26, 17, 20154, 1444),
)


def count_words(action, B):
    # No symmetry quotient. Each position is independently filled before
    # the last two coordinates of the coefficient sum are tested.
    h = 1 if action == 1 else 2 if action == 73 else 3
    states = Counter({(0,0,0):1})
    fixed = action in (121,211)
    terms = [(a,b,a*a+a*b+b*b) for a,b in product(range(-5,6),repeat=2)
             if a*a+a*b+b*b <= B]
    for i in range(36//h):
        out = Counter()
        for (x,y,t),n in states.items():
            for a,b,q in terms:
                if t+q <= B:
                    out[0 if fixed else x+a,0 if fixed else y+b,t+q] += n
        states = out
    return [states[0,0,t] for t in range(1,B+1)]


def digest(b):
    return sha256(b).hexdigest()


def command(name,args,stdin,cache):
    # A separate atomic receipt for each parameter set. Do not reuse
    # executables from the cache. Include compiler, flags and source in the hash.
    args,build_id = args
    key = digest(build_id+stdin)
    f = cache/(name+'.json')
    if f.is_file():
        stamp,out_hash,value = json.loads(f.read_bytes())
        if stamp == key and digest(value.encode()) == out_hash:
            return value
    result = subprocess.check_output(args,input=stdin).decode()
    temp = f.with_suffix('.part')
    temp.write_text(json.dumps([key,digest(result.encode()),result])+'\n')
    temp.replace(f)
    return result


def compare(k, m, B, n, out):
    lines = out.splitlines()
    assert lines[0].startswith('limits ')
    u,v,b,shapes,pairs,hits = map(int,lines[0].split()[1:])
    assert (u,v,b,pairs,hits)==(k,m,B,n,0) and shapes>0
    assert len(lines) == B+1
    assert all(t.startswith('weight ') for t in lines[1:])
    rows = [list(map(int,t.split()[1:])) for t in lines[1:]]
    assert [x for x,*_ in rows]==list(range(1,B+1))
    assert sum(w[1] for w in rows)==pairs and all(w[3]==0 for w in rows)
    print(lines[0],flush=True)


def cpp(cache):
    cxx = os.environ.get('CXX','c++')
    compiler = shutil.which(cxx)
    if not compiler:raise FileNotFoundError(cxx)
    version = subprocess.check_output([cxx,'--version']) + digest(Path(compiler).read_bytes()).encode()
    cs = [isqrt(668*10**12)+333]+table()
    start = (' '.join(map(str,cs))+'\n').encode()
    with TemporaryDirectory() as tmp:
        def build(name):
            path=Path(tmp)/name
            src=HERE/(name+'.cpp')
            flags=['-std=c++17','-O3','-Wall','-Wextra']
            subprocess.run([cxx,*flags,src,'-o',path],check=True)
            return [path],version+repr(flags).encode()+src.read_bytes()
        toe = command('negative',build('negative'),b'',cache)
        print(toe,end='',flush=True)
        assert [list(map(int,t.split()[1:])) for t in toe.splitlines()] == [
            [75,3,3,3,0,1],[75,9,3,32,17,2],[75,37,3,721,1206,1],
            [75,111,3,3030,5640,1],[75,333,3,13991,27230,1],
            [49,37,13,3206,35869,0],[25,37,5,2589,8893,0]]
        aux = command('small',build('small'),start,cache)
        print(aux,end='',flush=True)
        assert aux.splitlines()[0]=='periods 1961617 1'
        assert [list(map(int,line.split()[1:])) for line in aux.splitlines()[1:]] == [
            [1,49,0,1,2],[2,19,0,1,4114],[3,21,0,1,622],
            [1,49,1,0,6],[2,25,1,0,257658],[3,25,1,0,6],
            [1,49,1,1,0],[2,19,1,1,6],[3,21,1,1,0]]
        first = build('weights')
        second = build('supports')
        for k,m,s,n,v in RUNS:
            h = 1 if k==1 else 2 if k==73 else 3
            for t,count,r in ((m,n,3),(-s,v,9)):
                cap = (27889//(r*t*t)-1)//h
                out = command(f'weights-{k}-{t}',first,start+f'{k} {t}\n'.encode(),cache)
                compare(k,abs(t),cap,count,out)
            audit = command(f'supports-{k}',second,start+f'{k} {m} {s}\n'.encode(),cache)
            rows = [list(map(int,t.split()[1:])) for t in audit.splitlines()]
            B = {1:5,73:9,10:9,121:3,211:4}[k]
            assert [t[:2] for t in rows] == [[k,j] for j in range(1,B+1)]
            assert [t[5] for t in rows] == count_words(k,B)
            print('Support enumeration',k,sum(t[3] for t in rows),
                  sum(t[4] for t in rows),sum(t[5] for t in rows),flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,help='keep small C++ output receipts here')
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument('--cpp-only', action='store_true')
    actions.add_argument('--python-only', action='store_true')
    a = parser.parse_args()
    if not a.cpp_only:
        for name in ('toeplitz','extras','witnesses'):
            subprocess.run([sys.executable,'-B',HERE/(name+'.py')],check=True)
    if not a.python_only:
        with TemporaryDirectory() as t:
            cache = a.cache if a.cache else Path(t)
            cache.mkdir(parents=True,exist_ok=True)
            cpp(cache)
    print('Selected spectral checks passed.')


if __name__=='__main__':
    main()
