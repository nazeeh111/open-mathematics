"""Recompute all norms by 12 by 12 integer determinants and verify the ideal test."""
from collections import Counter
from math import prod
from pathlib import Path
from functools import cache
from struct import pack, unpack
from hashlib import sha256
import json
from periods import H, Z, prime_table, det, matrix
from characters import force

here = Path(__file__).resolve().parent
ix = {u:k%12 for k,u in enumerate(Z)}
sites = [(i%3,ix.get(i%37,-1)) for i in range(111)]
reps = [(37+75*j)%111 for j in Z[:12]]


def decode(v):
    assert 0<=v<4**18
    cols = [[2*((v>>(34-6*k-2*i))&3)-3 for i in range(3)] for k in range(6)]
    cols += [[-u[0],-u[2],-u[1]] for u in cols]
    cols.append([1,-1,1])
    return [cols[j][i] for i,j in sites]


def target(a):
    # At most 111*3^2 per coefficient, so base 2^16 is enough.
    b = [(3+u)//2 for u in a]
    left = int.from_bytes(pack('<111H',*b),'little')
    right = int.from_bytes(pack('<111H',b[0],*b[:0:-1]),'little')
    cyc = (left*right)%((1<<(111*16))-1)
    t = [-x for x in unpack('<111H',cyc.to_bytes(222,'little'))]
    t[0] += 167
    return t


def key(t):
    # Coefficients in the H-period basis. Rotating them applies z -> z^(2^k).
    row = [t[i]-t[(i-37)%111]-t[37]+t[0] for i in reps]
    dbl = row+row
    return min(tuple(dbl[i:i+12]) for i in range(12))


def recheck(t):
    assert all(t[i]==t[10*i%111]==t[-i] for i in range(111))
    return det(matrix(t))


def run(rows,xs,extra,record=None,progress=None):
    if record is None:
        record = json.loads((here/'records.json').read_text())
    assert record['exception']==[]
    accept = prime_table(record['primes'])
    info = dict(record['witness'])
    assert len(info)==len(record['witness'])
    for n,proof in info.items():
        assert n>0
        if type(proof) is int:
            accept(proof)
        else:
            for p,e in proof:
                accept(p)
    groups = {}
    values = {}
    seen = set()
    counts = Counter()
    pairs = []
    for idx,r,k,v in rows:
        assert v not in seen
        seen.add(v)
        a = decode(v)
        assert sum(a[1::3])==5+6*r and a.count(3)==a.count(-3)==3*k
        assert [sum(a[j::37]) for j in [0]+Z[:12]]==xs[idx]
        t = target(a)
        u = key(t)
        if u not in values:
            values[u] = recheck(t)
        n = values[u]
        assert n and (n%37==0)==(r==0)
        test = (u,idx not in extra)
        if test not in groups:
            groups[test] = force(t,n,info[n] if n>0 else None,test[1])
        why = groups[test]
        counts[why] += 1
        pairs.append([idx,r,k,v,n,why])
        if progress and len(seen)%16384==0:
            progress(len(seen),len(values),dict(counts))
    assert set(info)=={n for n in values.values() if n>0}
    print("mixed",len(seen),"period orbits",len(values),"tests",len(groups),
          "norms",len(set(values.values())),dict(counts),flush=True)
    return pairs
