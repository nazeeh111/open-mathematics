"""Standalone runner for the two ideal calculations and sign searches."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import json
import subprocess
import zlib

from columns import run as columns
from cosines import table
from mixed import run as mixed
import local_tests

HERE = Path(__file__).resolve().parent
B = ["320311103120133210030323012113312100112212120112111221311210112222213000321222333121221110122122322320312210120",
     "323221011222212100213201231232200210211122112001201212131130032322222212121312211212322103200112110222202232202"]
if not __debug__:
    raise SystemExit("Run Python without -O.")


def digest(b):
    return sha256(b).hexdigest()


class Jobs:
    """Immutable cache entries contain the input hash and both output hashes."""
    def __init__(self,temp,cache=None):
        self.temp = Path(temp)
        self.cache = Path(cache) if cache else self.temp
        self.cache.mkdir(parents=True,exist_ok=True)

    def __call__(self,name,data,*args):
        src = HERE/(name+'.cpp')
        if not src.exists():
            src = HERE.parents[1]/'code'/(name+'.cpp')
        cfg = json.dumps([name,list(args)]).encode()
        key = digest(cfg+b'\0'+src.read_bytes()+b'\0'+data)
        output = self.cache/(name+'-'+key+'.z')
        if not output.is_file():
            exe = self.temp/name
            if not exe.is_file():
                subprocess.run([os.getenv('CXX','c++'),'-std=c++17','-O3','-Wall','-Wextra',
                                str(src),'-o',str(exe)],check=True)
            trial = subprocess.run([str(exe),*map(str,args)],input=data,capture_output=True)
            if trial.returncode:
                raise RuntimeError((name,trial.returncode,trial.stderr[-500:]))
            a,b = trial.stdout,trial.stderr
            row = [key,digest(a),digest(b),a.decode(),b.decode()]
            tmp = output.with_suffix('.tmp')
            tmp.write_bytes(zlib.compress(json.dumps(row).encode(),1))
            tmp.replace(output)
        k,d,e,a,b = json.loads(zlib.decompress(output.read_bytes()))
        assert (k,d,e)==(key,digest(a.encode()),digest(b.encode()))
        return a,b


def line(v):
    return ' '.join(map(str,v))+'\n'


def first(jobs,xs):
    c = table()
    data = line([25846028])+line(c)+''.join(line(x[1:]+[1]) for x in xs)
    left,counts = jobs('first',data.encode())
    data = line(c)+''.join(line([i]+x[1:7]) for i,x in enumerate(xs))
    right,_ = jobs('check_first',data.encode())
    *heads,total = right.splitlines()
    assert total=='total 219 42473427 106808'
    def parse(lines):
        return sorted(tuple(map(int,u.split())) for u in lines)
    a = parse(left.splitlines())
    assert a==parse(heads) and len(set(a))==len(a)==106808
    assert digest(str(a).encode())=='62bd2eff65f858974df332115da9e8a1c067f924512a0fee71f091b687d0992f'
    hist = Counter(r[:3] for r in a)
    check = {}
    volume = 0
    for i,r,k,n,passed in parse(counts.splitlines()):
        assert (i,r,k) not in check and 0<=passed<=n
        check[i,r,k] = passed
        volume += n
    assert volume==42473427 and Counter(check)==hist
    print("first arrays",volume,len(a),flush=True)
    return a


def sign_check(i,line):
    tag,rank,lag,s = line.split()
    assert tag=='word' and int(rank)==24+2*i
    assert len(s)==333 and s.count('+')==167 and s.count('-')==166
    b = [1 if v=='+' else -1 for v in s]
    assert [sum(b[j::111]) for j in range(111)]==[int(v)*2-3 for v in B[i]]
    # Direct XOR of the two negative supports at every lag.
    z = sum(1<<j for j,h in enumerate(b) if h<0)
    mask = (1<<333)-1
    C = [333-2*((z^((z<<j)|(z>>(333-j))))&mask).bit_count() for j in range(333)]
    assert all((t-C[10*j%333])%3==0 for j,t in enumerate(C))
    fails = [j for j,t in enumerate(C) if t!=C[10*j%333]]
    assert fails and fails[0]==int(lag)
    return s,fails[0],len(fails)


def signs(jobs):
    words = {}
    for i,s in enumerate(B):
        m = [729,6561][i]
        tested = matches = agree = 0
        n = 1 if not i else 16
        for j in range(n):
            l,r = j*m//n,(j+1)*m//n
            raw,_ = jobs('moments',line([l,r,s]).encode())
            *lines,last = raw.splitlines()
            assert last.split()[0]=='totals'
            u,a,b,c,d,e,f = map(int,last.split()[1:])
            assert (u,a,b,c)==(24+2*i,l,r,(r-l)*m-(l==0))
            assert d==e and f==0 and lines==([f'systems {u} {d}'] if d else [])
            tested += c
            matches += d
        for l in range(0,m,729):
            r = l+729
            raw,_ = jobs('direct',line([s,l,r]).encode())
            *lines,last = raw.splitlines()
            assert last.split()[0]=='checked'
            a,b,c,d,e = map(int,last.split()[1:])
            assert (a,b,c)==(l,r,(r-l)*m-(l==0)) and d==e==len(lines)
            agree += d
            for u in lines:
                w,h,k = sign_check(i,u)
                assert w not in words
                words[w] = h,k
        assert tested==m*m-1 and matches==agree==[0,660][i]
        print("sign input",i,"nonzero vectors",tested,"consistent",matches,flush=True)
    counts = Counter(i for i,j in words.values())
    least = min(j for i,j in words.values())
    assert counts=={1:507,2:122,3:18,4:12,5:1} and least==214
    assert digest(''.join(sorted(words)).encode())=='9017714c29a53a695f52b080ee030f8991d5d3a123a40158c0a44c105603a206'
    print("first failures",sorted(counts.items()),"minimum failures",least,flush=True)


def arithmetic(jobs):
    local_tests.check()
    xs,extra = columns()
    a = first(jobs,xs)
    rows = mixed(a,xs,extra)
    assert Counter(r[-1] for r in rows)==dict(negative=15,valuation=64400,
                                             fixed=21411,c=19298,d=1495,e=189)
    assert digest(json.dumps(sorted(rows),separators=(',',':')).encode())==(
        '83ef2e72993cc6222e65e16525ac8945ed9073af7d56c1f1ee26ad507d0205aa')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache',type=Path,help='reuse completed C++ jobs in this directory')
    parser.add_argument('--only',choices=('arithmetic','signs','prior'))
    parser.add_argument('--full',action='store_true',help='also recompute the common-action search')
    parser.add_argument('--range',nargs=2,type=int,metavar=('START','END'),
                        help='add just these prior projection inputs, excluding END')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        jobs = Jobs(tmp,args.cache)
        if args.only in (None,'arithmetic'):
            arithmetic(jobs)
        if args.only in (None,'prior') or args.full or args.range:
            import prior
            prior.audit(B)
            if args.full and args.range:
                parser.error('--range and --full are mutually exclusive')
            if args.full:
                prior.replay(jobs)
            if args.range:
                prior.replay(jobs,*args.range,signs=False)
        if args.only in (None,'signs'):
            signs(jobs)


if __name__=='__main__':
    main()
