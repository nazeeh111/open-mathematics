"""Read the signed disagreements from two adaptive residue-field powers.

For example, run "python3 -B decode.py 10 6 5" to select the second
frequency, then "python3 -B decode.py 10 6 5 10 7 7" to decode.
No assertion is made that any surviving placement has a sign lift.
"""
import argparse
from collections import defaultdict
import measure as M
if not __debug__:raise RuntimeError('Enable assertions.')


def table():
    data=M.E.archive(M.HERE/'remaining.json')
    T,codes=M.tables()
    buckets=defaultdict(list)
    for j,w in data:
        u=tuple(zip(w[::2],w[1::2]))
        spec,_=M.spectrum(u,T,codes)
        for k in M.units:
            powers=tuple(spec[M.absolute(h*k)]for h in (1,2,4))
            buckets[powers[0]].append((k,u,powers))
    dec={}
    for a,group in buckets.items():
        for f in (2,4):
            i=1 if f==2 else 2
            d={p[i]:(k,u)for k,u,p in group}
            if len(d)==len(group):
                dec[a]=f,d
                break
        else:raise ValueError('separation failed')
    assert sum(len(v)for f,v in dec.values())==14256
    return dec


def encode(v):
    assert len(v)==3 and all(0<=t<11 for t in v)
    return v[0]+11*v[1]+121*v[2]


def decode(t,a,b):
    k,u=t[a][1][b]
    return sorted((k*i%333,v)for i,v in u)


def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('readings',nargs='*',type=int)
    a=p.parse_args().readings
    if len(a) not in (3,6) or not all(0<=x<11 for x in a):
        p.error('Supply one or two triples of residues from 0 through 10.')
    t=table()
    h=encode(a[:3])
    if h not in t:raise SystemExit('First value outside the list.')
    f,d=t[h]
    print('Required second frequency',f,'candidates before this reading',len(d))
    if len(a)==3:return
    b=encode(a[3:])
    if b not in d:raise SystemExit('Second value outside the list for this first value.')
    w=decode(t,h,b)
    print('Positive sites',[i for i,v in w if v==1])
    print('Negative sites',[i for i,v in w if v==-1])
    print('Up to translation, reflection and overall sign. No completion is known.')

if __name__=='__main__':run()
