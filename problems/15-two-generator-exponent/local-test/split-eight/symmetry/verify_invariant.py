"""Replay the short invariant-character dependence without orbit enumeration."""
from functools import cache
from collections import Counter
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from verify import mm,mul,det,generate,e,I
S=[a for a in range(256) if det(a)==1]
special='--special-columns' in sys.argv
GL=S if special else [a for a in range(256) if det(a)]
T=[[mm(a,b) for b in range(256)] for a in range(256)]
inverse={h:next(s for s in S if T[h][s]==I) for h in S}
@cache
def canon(a,b,d):
    h=min(T[T[s][d]][inverse[s]] for s in S)
    return h,min((T[T[s][a]][c],T[T[s][b]][c]) for s in S if T[T[s][d]][inverse[s]]==h for c in GL)
def term(x,y):
    a,h=x;b,k=y
    if x==y:return ('diagonal',),0
    u=canon(a,b,T[k][inverse[h]]);v=canon(b,a,T[h][inverse[k]])
    return ('pair',min(u,v)), 2 if u==v else 1 if u<v else -1
def raw(q,letters):
    orbit=[]
    for _ in range(4):
        orbit.extend(letters);letters=[(mul(q,x),s) for x,s in letters]
    out=Counter()
    for k,((a,h),s) in enumerate(orbit):
        out['single',(1+det(a) if special else 2) if det(a) else int(bool(a))]+=s
        for y,t in orbit[k+1:]:
            key,p=term((a,h),y);out[key]+=s*t*p
    return out
def verify():
    G,ids=generate(15360);target=raw((I,I),[(e,1)]);total=Counter()
    data=json.loads(Path(__file__).with_name('special-invariant.json' if special else 'invariant.json').read_text())
    for m,tag,q,i,j in data:
        x=G[q];u=G[i];v=G[j];xx=mul(x,x)
        assert mul(xx,xx)==e and (x[1]!=I or not det(x[0]))
        if tag=='one':row=raw(x,[(u,1)])
        elif tag=='two':row=raw(x,[(u,2)])
        elif tag=='mixed':
            row=raw(x,[(u,1),(v,1)])
            row.subtract(raw(x,[(u,1)]));row.subtract(raw(x,[(v,1)]))
        elif tag=='central':row=raw(x,[(u,-1),(v,-1),(u,1),(v,1)])
        else:
            assert tag=='shear';row=Counter()
            for _ in range(4):
                key,r=term(u,v);row[key]+=2*r;u=mul(x,u)
        total.update({k:m*v for k,v in row.items()})
    total.subtract(target);assert all(v%4==0 for v in total.values())
    print('Verified',len(data),'signed raw Z/4 rows by direct orbit minimization.')
if __name__=='__main__':verify()
