"""Additional two-centre routes for orders ten, eleven and three exceptions."""
from itertools import combinations
from pathlib import Path
import json
import runpy
import sys

base=runpy.run_path(str(Path(__file__).with_name('link-search.py')))
raw,find=base['raw'],base['find']


def extended(code,addition):
    n,E=raw(code)
    for pair in addition:
        for v in pair:E.append((v,n))
        n+=1
    bits=''.join(str(int((i,j) in E)) for j in range(n) for i in range(j))
    body=''.join(chr(63+int((bits[i:i+6]+'00000')[:6],2)) for i in range(0,len(bits),6))
    return chr(n+63)+body


def first_per_split(rows):
    kept={}
    for r in rows:kept.setdefault(tuple(r[0]),r)
    return list(kept.values())


def choose(g,label):
    n,E=raw(g)
    i,j=divmod(label,6)
    tips=[x for x in range(n) if sum(x in e for e in E)==3]
    u,v=tips[i],tips[j]
    for r in find(g,True):
        X,Y,a,b,_=r
        if (u in X)==(v in X):continue
        d=dict(zip(X+Y,a+b))
        risk=int(d[u]==d[v])
        for side in (X,Y):
            x,y=[z for z in side if z not in (u,v)]
            risk+=int(d[x]==d[y])
        if risk<=1 and any(d.values()):return r
    raise ValueError(g)


def emit(*row):
    print(json.dumps(row,separators=(',',':')),flush=True)


def extras():
    g="H?opvbE"
    for p in combinations(((0,1),(2,3),(4,5)),2):
        A=first_per_split(find(extended(g,p),True))
        emit(g,p,A)


if __name__=="__main__":
    for line in open(sys.argv[1]):
        g=line.strip()
        if g[0] in 'IJ':
            rows=find(g,True)
            emit(g,[],rows if g[0]=='I' else first_per_split(rows))
    for line in open(sys.argv[2]):
        _,g,slot=line.split()
        emit(g,[],[choose(g,int(slot))])
    extras()
