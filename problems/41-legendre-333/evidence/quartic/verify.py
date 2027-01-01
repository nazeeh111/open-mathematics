"""A reproducible, restricted quartic-character sign search.

Without flags, check the ledger, generate and compare all phase words,
then check all lags directly on the 130 entries that passed the filter.
--all repeats the entire enumeration in both programs.
--smoke repeats one complete interval in both programs.
"""
import argparse
import hashlib
from math import gcd
from pathlib import Path
import os
import subprocess
import tempfile

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
here = Path(__file__).resolve().parent
n = 333


def build(name, directory):
    src = here/(name+'.cpp')
    out = directory/name
    subprocess.run([os.getenv("CXX","c++"),"-std=c++17","-O3",str(src),"-o",str(out)],
                   check=True)
    return out


def cases():
    units = {k for k in range(1,n) if gcd(n,k)==1}
    step = set()
    for k in units:
        orbit = {u*11**i%n for u in (k,pow(k,-1,n)) for i in range(6)}
        assert orbit<=units
        step.add(min(orbit))
    assert len(step)==19 and len(units)==216
    return [(k,i,min(i+99,561)) for k in sorted(step) for i in range(0,561,99)]


def phases(paths):
    x,y = [subprocess.check_output([str(p),'phases']) for p in paths]
    assert x==y
    rows = {int(i):list(map(int,v)) for i,v in
            (s.split() for s in x.decode('ascii').splitlines())}
    assert set(rows)=={i for i in range(5320) if i%1330}
    assert all(len(v)==333 and set(v)<=set(range(4)) for v in rows.values())
    reps = [i for i in sorted(rows) if min(e*i*11**j%5320 for e in (-1,1)
                                           for j in range(6))==i]
    assert len(rows)==5316 and len(reps)==561
    return rows,reps


def check_hit(k, alpha, beta, t, phases):
    # This loop uses ordinary sign products. It recomputes all 332 lags.
    w = [(phases[alpha][j]+phases[beta][(k*j+t)%n])%4 for j in range(n)]
    a = [1 if v in (0,1) else -1 for v in w]
    b = [1 if v in (0,3) else -1 for v in w]
    assert abs(sum(a))==abs(sum(b))==1
    a,b = [[u*sum(v) for u in v] for v in (a,b)]
    c = [sum(a[j]*a[j-s]+b[j]*b[j-s] for j in range(n)) for s in range(1,n)]
    assert c[:5]==[-2]*5 and any(t!=-2 for t in c)
    return sum(t!=-2 for t in c),sum(((t+2)//4)**2 for t in c)


def read(rows,reps):
    ledger = (here/'blocks.txt').read_bytes().splitlines()
    jobs = cases()
    assert len(ledger)==len(jobs)==114
    counts = [0]*8
    checked = []
    for key,row in zip(jobs,ledger,strict=True):
        a,b = [list(map(int,v.split())) for v in row.split(b'|')]
        k,i,j = key
        assert a[:3]==b[:3]==list(key) and len(a)==16 and a[:11]==b[:11]
        assert a[3]==(j-i)*n*len(rows) and a[3:10]==sorted(a[3:10],reverse=True)
        assert a[9]*332==a[10] and a[12]==b[11]
        assert len(b)==12+a[9]*5
        hits = [b[t:t+5] for t in range(12,len(b),5)]
        assert len({tuple(h[:3]) for h in hits})==a[9]
        assert b[11]==min((h[-1] for h in hits), default=2**64-1)
        if hits:
            assert a[13:]+a[11:13] in hits
        for alpha,beta,t,d,m in hits:
            assert alpha in reps[i:j] and beta in rows and 0<=t<n
            assert check_hit(k,alpha,beta,t,rows)==(d,m)
        counts = [x+y for x,y in zip(counts,a[3:11],strict=True)]
        checked.append((key,[a,b]))
    assert counts==[18868860252,144103828,8878364,548409,34048,2082,130,43160]
    print("Recorded filter counts",counts[:7],flush=True)
    print("Confirmed rejections",counts[6],"direct nonzero lag checks",counts[7],flush=True)
    return checked


def replay(path, jobs, which, cache):
    """Cache only intervals whose output exactly matches the given ledger."""
    source = (here/(path.name+'.cpp')).read_bytes()
    with subprocess.Popen([str(path)],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        for key,result in jobs:
            query = (' '.join(map(str,key))+'\n').encode()
            expected = (' '.join(map(str,result[which]))+'\n').encode()
            tag = hashlib.sha256(source+query+expected).hexdigest()
            marker = cache/tag
            if marker.exists() and marker.read_bytes()==expected:
                continue
            proc.stdin.write(query)
            proc.stdin.flush()
            reply = proc.stdout.readline()
            if reply!=expected:
                if reply.startswith(b'solution'):
                    print(reply,proc.stdout.readline(),proc.stdout.readline(),flush=True)
                raise ValueError((path.name,key,reply,expected))
            tmp = marker.with_suffix('.pending')
            tmp.write_bytes(reply)
            tmp.replace(marker)
            print("Verified",path.name,*key,flush=True)
        proc.stdin.close()
        assert proc.wait()==0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    g = parser.add_mutually_exclusive_group()
    g.add_argument('--all',action='store_true')
    g.add_argument('--smoke',action='store_true')
    parser.add_argument('--cache',type=Path)
    options=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        store = options.cache or root
        store.mkdir(exist_ok=True,parents=True)
        paths = [build(v,root) for v in ('scan','alternate')]
        jobs = read(*phases(paths))
        if options.smoke or options.all:
            for j,p in enumerate(paths):
                replay(p, jobs if options.all else jobs[1:2], j, store)


if __name__=='__main__':
    main()
