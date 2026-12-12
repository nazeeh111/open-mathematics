"""Replay normalized degree-101 and degree-102 selector exclusions at 164."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from even_factors import gcd, quotient
from golay_support import product, star
from signs_mod8 import classify

N = 164
J = (1 << N) - 1
F, G = 0x17ce7d, 0x1b4e5b

def factors(sw, u):
    f, g = (G,F) if sw else (F,G)
    assert product(f,g)==(1<<41)-1
    p = g
    for a in [f]*4 + [3]*u:
        p = product(p,a)
    return p, quotient(J,p)

def lag_proof(s,t):
    """Eliminate edge incidences, storing the witness subset of lags."""
    basis = {}
    equations = {}
    for k in range(1,N):
        edges = [(i,i+k) for i in range(N-k) if s>>i&1 and s>>(i+k)&1
                 and (t>>i ^ t>>(i+k))&1 == 0]
        assert len(edges)%2 == 0
        r = (len(edges)//2)&1
        for i,j in edges:
            r ^= 2<<i ^ 2<<j
        equations[k] = r
        lags = 1<<k
        while r>1:
            bit = r.bit_length()
            if bit not in basis:
                basis[bit] = (r,lags)
                break
            z,a = basis[bit]
            r ^= z
            lags ^= a
        if r == 1:
            total = 0
            for j,row in equations.items():
                if lags>>j&1:
                    total ^= row
            assert total == 1
            return hex(lags)
    return None

def audit(sw,u,lines,log):
    p,q = factors(sw,u)
    d,e = p.bit_length()-1,q.bit_length()-1
    np,nq,start,end,hits = log.split()
    assert (int(np,16),int(nq,16),int(start),int(end))==(p,q,0,1<<(e//2))
    rows = sorted((int(i),int(h,16),int(k,16)) for i,h,k in
                  (line.split() for line in lines.splitlines()))
    assert len(set(rows))==len(rows)
    cases = []
    summary = Counter()
    digest = hashlib.sha256()
    for i,h,k in rows:
        assert 0 <= i < int(end)
        assert h>>(e+1)==k>>(d+1)==0 and h&k&1
        assert h^star(h,e+1)==q and k^star(k,d+1)==p
        assert (h>>1)&((1<<(e//2))-1)==i^(i>>1)
        assert gcd(h,q)==1
        s,t = product(p,h),product(q,k)
        assert s^star(s,N)==t^star(t,N)==J
        assert product(s,t)==product(J,s&t)
        assert gcd(s,J)==p
        digest.update(f'{i} {h:x} {k:x}\n'.encode())
        assert gcd(t,J) == product(q,gcd(k,p))
        if any(t == quotient(J,1|(1<<r)) for r in (1,2,41,82)):
            summary['regular'] += 1
            continue
        proof = lag_proof(s,t)
        verdict,detail = classify(N,s,t,20)
        assert bool(proof)==(verdict=='parity')
        assert verdict in ('parity','mod8','exact'),(i,hex(s),hex(t),verdict,detail)
        summary[verdict] += 1
        cases.append([i,hex(s),hex(t),verdict,proof or detail])
    assert summary['regular']==1025-u
    return dict(swap=sw,u=u,raw=int(end),primitive=(1<<30)-(1<<20),low64=int(hits),
                pairs=len(rows),sha256=digest.hexdigest(),counts=dict(summary),cases=cases)

if __name__=='__main__':
    assert __debug__, 'run without -O'
    parser = argparse.ArgumentParser()
    parser.add_argument('folder',type=Path)
    parser.add_argument('--binary',type=Path)
    parser.add_argument('--threads',type=int,default=4)
    args=parser.parse_args()
    args.folder.mkdir(parents=True,exist_ok=True)
    result = []
    for sw in (0,1):
        for u in (2,1):
            path=args.folder/f'{sw}-{u}.txt'
            log=path.with_suffix('.log')
            if args.binary:
                with path.open('w') as out, log.open('w') as err:
                    subprocess.run([str(args.binary.resolve()),str(sw),'4','1',str(u),'0',
                                    str(1<<(32-u)),str(args.threads)],stdout=out,stderr=err,check=True)
            result.append(audit(sw,u,path.read_text(),log.read_text()))
    print(json.dumps(result,indent=2,sort_keys=True))
