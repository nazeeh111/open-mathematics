"""Independent evaluation of Ahmed and the two Truth Mines packings.

Run with Python assertions enabled. Only the three pinned data files are
queried. The physical costs and union sums are rebuilt from letters here.
The C++ companion checks all pairs of summands, from the same parsed data.
"""
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
ROOT=Path(__file__).resolve().parents[1]
SUB='truth/experiments/seven-cycle-rectangle-repacking/'
REV='007efca4cef7f9f63221d57ec476a74ef0558c2a'


def read(p):
    return json.loads(p.read_bytes())


def grammar(root, name):
    key=SUB+name+'-grammar.json.gz'
    b=(root/key).read_bytes()
    assert sha256(b).hexdigest()==read(ROOT/'sources.json')[key]
    return json.loads(gzip.decompress(b))


def integer(x,n):
    assert type(x)==int and 0<=x<n
    return x


def append(doc, sizes, widths, payload):
    for shape in doc['shapes']:
        pos=len(sizes)
        d,op,rows=map(shape.get,['dim','kind','rows'])
        assert type(d)==int and 1<=d<=700 and rows
        if op=='product':
            left,right=(integer(k,pos) for k in shape['children'])
            assert widths[left]+widths[right]==d
        else:
            assert op in ('letter','mixed') and not shape.get('children')
            left=right=-1
        payload.append(f'{op} {d} {len(rows)} {left} {right}')
        ns=[]
        for r in rows:
            terms=[]
            total=0
            for t in r:
                if op=='letter':
                    assert d==1
                    terms.extend([integer(t,7),0])
                    total+=1
                elif op=='mixed':
                    a,b=t
                    assert widths[integer(a,pos)]==d
                    total+=sizes[a][integer(b,len(sizes[a]))]
                    terms.extend([a,b])
                else:
                    a,b=t
                    total+=sizes[left][integer(a,len(sizes[left]))]*sizes[right][integer(b,len(sizes[right]))]
                    terms.extend([a,b])
            ns.append(total)
            payload.append(' '.join(map(str,[len(r),*terms])))
        if 'mass' in shape:
            assert ns==list(map(int,shape['mass']))
        sizes.append(ns)
        widths.append(d)
    i,j=doc['root']
    assert widths[integer(i,len(sizes))]==700
    return sizes[i][integer(j,len(sizes[i]))]


def grid(m):
    l,r=3*10**30,4*10**30
    target=m*10**21000
    while l+1<r:
        k=(l+r)//2
        if k**700<target:
            l=k
        else:
            r=k
    assert l**700<target<r**700
    return f'{l//10**30}.{l%10**30:030d}'


def replay(root, scanner):
    raw=grammar(root,'physical')
    sizes,widths,payload=[],[],[]
    a=append(raw,sizes,widths,payload)
    records=read(ROOT/'data/replays.json')
    assert a==int(records['ahmed']['M'])
    stats=[]
    shapes=raw['shapes'].copy()
    # The two extensions have separate address spaces after the common prefix.
    # Rebase mixed sources and product dependencies to send both to one scanner.
    n=len(shapes)
    for name in ['terminal','cross-decomposition']:
        obj=grammar(root,name)
        shift=len(shapes)-n
        def addr(j):
            return j if j<n else j+shift
        if shift:
            for s in obj['shapes']:
                if s['kind']=='mixed':
                    s['rows']=[[[addr(i),k] for i,k in r] for r in s['rows']]
                if s['kind']=='product':
                    s['children']=list(map(addr,s['children']))
            obj['root'][0]=addr(obj['root'][0])
        for i,s in enumerate(obj['shapes']):
            deps=s.get('children') or []
            if s['kind']=='mixed':
                deps=[x for r in s['rows'] for x,y in r]
            assert all(0<=u<n or n+shift<=u<n+shift+i for u in deps)
        assert n+shift<=obj['root'][0]<n+shift+len(obj['shapes'])
        m=append(obj,sizes,widths,payload)
        shapes.extend(obj['shapes'])
        stats.append(dict(name=name,dimension=700,M=str(m),lower=grid(m)))
    p='\n'.join([str(len(shapes)),*payload,''])
    result=subprocess.run([str(scanner.resolve())],input=p,text=True,capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr)
    summaries=[list(map(int,x.split())) for x in result.stdout.splitlines()]
    assert len(summaries)==len(shapes)
    for k,(row,shape) in enumerate(zip(summaries,shapes,strict=True)):
        assert row[:4]==[k,widths[k],len(sizes[k]),sum(comb(len(r),2) for r in shape['rows'])]
    M=int(read(ROOT/'data/direct.json')['result']['M'])
    u,v=(int(d['M']) for d in stats)
    du=int(read(ROOT/'data/du.json')['M'])
    assert M**700>du**350>v**350>u**350>int(records['c23']['M'])**350>a**350
    return dict(revision=REV,shared_shapes=n,shapes=len(shapes),
                states=sum(map(len,sizes)),summand_pairs=sum(t[3] for t in summaries),codes=stats)


if __name__=='__main__':
    outcome=replay(Path(sys.argv[1]),Path(sys.argv[2]))
    print(json.dumps(outcome,indent=2))
    if len(sys.argv)==3:
        assert outcome==read(ROOT/'data/truth.json')
    else:
        assert sys.argv[3:]==['--report']
