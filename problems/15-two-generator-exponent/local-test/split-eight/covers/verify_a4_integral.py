"""Replay weighted relations by canonicalizing only the raw coordinates present."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1]))
from verify_dependence import IDENTITY as I, determinant, multiply

mm = [[multiply(a, b) for b in range(256)] for a in range(256)]
sl = [a for a in range(256) if determinant(a) == 1]
gl = [a for a in range(256) if determinant(a)]
borel = [a for a in sl if not (a & 48)]
log = {1: 0, 2: 1, 3: 2}
e = (0, I)
def mul(x,y):
    return x[0]^mm[x[1]][y[0]],mm[x[1]][y[1]]
def powq(x,n):
    y=e
    for _ in range(n):y=mul(y,x)
    return y
s = (0,69)
t = next((0,k) for k in sl if k!=I and powq((0,k),3)==e
         and mul(s,(0,k))!=e and powq(mul(s,(0,k)),5)==e)
elements=[e];seen={e}
for x in elements:
    for y in ((I,I),s,t):
        w=mul(x,y)
        if w not in seen:seen.add(w);elements.append(w)
assert len(elements)==15360
@cache
def columns(A,B):
    pairs=[(mm[A][c],mm[B][c],2*log[determinant(c)]%3) for c in gl]
    a,b=min((a,b) for a,b,_ in pairs)
    return a,b,{k for x,y,k in pairs if (x,y)==(a,b)}

def verify(path):
    _,_,weights,mode=path.stem.split('-')
    a,b,c=map(int,weights)
    opposite=mode=='distinct'
    right=[mm[mm[20][h]][20] for h in borel] if opposite else borel
    @cache
    def orientations(h,k,diagonal):
        candidates=[]
        for s in borel:
            for t in right:
                H=mm[mm[s][h]][t];K=mm[mm[s][k]][t]
                w=a*log[s&3]+b*log[t>>6 if opposite else t&3]
                candidates.append((H,K,s,w,1))
                if not diagonal:candidates.append((K,H,s,w,-1))
        H,K=min((H,K) for H,K,*_ in candidates)
        return H,K,[(s,w,sg) for X,Y,s,w,sg in candidates if (X,Y)==(H,K)]
    @cache
    def canonical(x,y,diagonal):
        A,h=x;B,k=y
        H,K,ops=orientations(h,k,diagonal)
        best=(256,256);phases=set()
        for s,w,sg in ops:
            X,Y=mm[s][A],mm[s][B]
            if sg<0:X,Y=Y,X
            u,v,cp=columns(X,Y)
            if (u,v)>best:continue
            if (u,v)<best:best=u,v;phases.clear()
            for z in cp:phases.add((sg,(-w-c*z)%3))
        if len({z for _,z in phases})>1:return None
        sg,z=next(iter(phases))
        scale=sg if len(phases)==1 else 2
        return (diagonal,H,K,best),scale,z

    raw=Counter()
    def equation(q,word,mult,rot):
        # A word is a chronological list of signed generator indices.
        # For a bad q its scaled eighth power on a length-four orbit has
        # coefficient sum of its letters and one alternating pair per
        # chronological crossing, including signs.
        all_letters=[]
        for j in range(4):
            h=powq(q,j)
            all_letters.extend((mul(h,x),sg) for x,sg in word)
        for j,(x,sg) in enumerate(all_letters):
            raw[x,x,True,rot]+=mult*sg
            for y,tg in all_letters[j+1:]:
                if x!=y:raw[x,y,False,rot]+=mult*sg*tg

    def orbit(q,i):return [mul(powq(q,t),i) for t in range(4)]
    records=json.loads(path.read_text())
    for coef,tag,q,i,j,rot in records:
        q,i,j=elements[q],elements[i],elements[j]
        assert powq(q,4)==e and (q[1]!=I or not determinant(q[0]))
        if tag=='one':equation(q,[(i,1)],coef,rot)
        elif tag=='two':equation(q,[(i,1),(i,1)],coef,rot)
        elif tag=='mixed':
            equation(q,[(i,1),(j,1)],coef,rot)
            equation(q,[(i,1)],-coef,rot)
            equation(q,[(j,1)],-coef,rot)
        elif tag=='central':
            equation(q,[(i,-1),(j,-1),(i,1),(j,1)],coef,rot)
        else:
            assert tag=='shear'
            for x in orbit(q,i):
                if x!=j:raw[x,j,False,rot]+=2*coef
    equation((I,I),[(e,1)],-1,False)
    totals=Counter()
    for (x,y,diagonal,rot),n in raw.items():
        if not n%4:continue
        v=canonical(x,y,diagonal)
        if v is None:continue
        key,amp,z=v
        z=(z+rot)%3;n*=amp
        if z!=1:totals[key,0]+=n if z==0 else -n
        if z!=0:totals[key,1]+=n if z==1 else -n
    assert all(n%4==0 for n in totals.values()), path
    print(path.name,len(records),'terms verified on raw generator and commutator coordinates')

if __name__=='__main__':
    for p in sorted(here.glob('a4-gr4-*.json')):verify(p)
