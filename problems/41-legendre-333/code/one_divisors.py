"""Primitive norm certificates for the one-sided sign calculation.

Each line corresponds to one survivor, in the order of one_cases.spectra.
A dot means that the norm itself is prime. A minus sign denotes a
nonpositive norm. The last factor of a product follows by division.
An exclamation mark introduces one prime sufficient for a local exclusion.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from pathlib import Path
from itertools import islice
import json
import os
import one_cases as cases
import one_factors as factors

if not __debug__:
    raise SystemExit('Run without Python optimization.')

E=cases.E
INDEX='86006c357eaa9654a7c5f572f0952c3228f219739aea0fead32bbd9903212732'
TOTAL=dict(negative=1256,inert=416406,fixed=115487,weak=228960)


def encoded(data):
    return json.dumps(data,separators=(',',':'),sort_keys=True).encode()+b'\n'


def sha(b):
    return sha256(b).hexdigest()


@cache
def book():
    x=(E/'one-divisors.json').read_bytes()
    assert sha(x)==INDEX
    t=json.loads(x)
    assert sorted(t)==list(cases.NAMES)
    return t


def table(name):
    b=(E/f'one-factors-{name}.txt').read_bytes()
    n,h=book()[name][1:]
    assert sha(b)==h and b.endswith(b'\n') and b.count(b'\n')==n
    return b.splitlines()


def verify():
    data=cases.read()
    total=Counter()
    for n in cases.NAMES:
        counts,k,digest=book()[n]
        assert sum(counts.values())==k==data['sign'][n][2]
        lines=table(n)
        assert lines.count(b'-')==counts['negative']
        assert sum(row[:1]==b'!'for row in lines)<=counts['inert']
        assert all(row and row.strip()==row for row in lines)
        total.update(counts)
    assert total==TOTAL
    print('Primitive divisor records',dict(total),flush=True)


@cache
def library():
    """Optional explicitly selected local PARI library."""
    path=os.environ.get('LP333_LIBPARI')
    if not path:return None
    import ctypes as c
    pre=os.environ.get('LP333_LIBGMP')
    if pre:c.CDLL(str(Path(pre).resolve(strict=True)),mode=c.RTLD_GLOBAL)
    lib=c.CDLL(str(Path(path).resolve(strict=True)))
    def fn(name,result,*args):
        f=getattr(lib,name)
        f.argtypes=list(args)
        f.restype=result
        return f
    init=fn('pari_init',None,c.c_size_t,c.c_ulong)
    read=fn('gp_read_str',c.c_void_p,c.c_char_p)
    fmt=fn('GENtostr',c.c_void_p,c.c_void_p)
    free=fn('pari_free',None,c.c_void_p)
    save=fn('get_avma',c.c_size_t)
    restore=fn('set_avma',None,c.c_size_t)
    init(128000000,500000)
    def expr(q):
        a=save()
        try:
            s=fmt(read(q.encode('ascii')))
            try:return c.string_at(s).decode('ascii')
            finally:free(s)
        finally:restore(a)
    return expr


def parse(raw,line):
    k,code,g,*w=map(int,raw.split())
    assert len(w)==7 and 0<=g<=2 and 0<=code<3**12
    n=factors.norm(w)
    ps,weak=factors.unpack(g,n,b''if line==b'.'else line)
    return (k,code,g,w,n,weak),ps


def check(rows,lines):
    primes=set()
    counts=Counter()
    for a,b in zip(rows,lines,strict=True):
        (_,_,_,_,n,weak),ps=parse(a,b)
        primes.update(p for p,e in ps)
        if n<=0:key='negative'
        elif weak is None:key='inert'
        else:key='weak'if weak else 'fixed'
        counts[key]+=1
    factors.prime_check(sorted(primes),library())
    return counts


@cache
def version():
    return [sha(Path(f).read_bytes())for f in (__file__,factors.__file__,cases.__file__)]


def receipt(path,key,produce):
    """Only reuse a completed calculation with matching inputs and result."""
    if path.exists():
        saved,d,v=json.loads(path.read_bytes())
        if saved==key and sha(encoded(v))==d:return v
    v=produce()
    tmp=path.with_suffix('.part')
    tmp.write_bytes(encoded([key,sha(encoded(v)),v]))
    tmp.replace(path)
    return v


def blocks(state,name,words,data):
    lines=table(name)
    rows=cases.spectra(state,name,words,data['sign'][name])
    for i in range(0,len(lines),500):
        seq=list(islice(rows,500))
        x=lines[i:i+500]
        assert len(seq)==len(x)
        key=[version(),name,i,sha(b'\n'.join(seq)),sha(b'\n'.join(x))]
        yield i,seq,x,key
    assert next(rows,None)is None


def replay(state,more=None):
    data=cases.read()
    path=state.folder/'one-divisors'
    path.mkdir(exist_ok=True)
    total=Counter()
    for n,words,M in cases.cases(data):
        counts=Counter()
        action=more(n,words,M,data)if more else None
        for i,rows,lines,key in blocks(state,n,words,data):
            f=path/f'{n}-{i}.json'
            part=receipt(f,key,lambda:check(rows,lines))
            counts.update(part)
            if action:action(i,rows,lines,key,part)
        assert counts==book()[n][0]
        if action:action.done()
        print('Primitive norm checks',n,dict(counts),flush=True)
        total.update(counts)
    assert total==TOTAL


if __name__=='__main__':verify()
