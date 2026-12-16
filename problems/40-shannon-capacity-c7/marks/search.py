
#!/usr/bin/env python3
"""Rebuild the selected local changes from the original table.

The first screen requires exact dominance in role counts and separation.
The second uses floating-point weights to rank shapes. Only the independent
integer checks in check.py and audit/marked.py certify a chosen construction.
"""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json,sys
from program import inputs,prepare,lists
from raw import check,STANDARD,DEN,plus
from groups import normal

WIDTHS=range(1,10)
TYPES=tuple(product(WIDTHS,(0,1)))


def estimate(p):
    return sum(v/(STANDARD/DEN)**(5*h) for h,v in p.items())


def changes(doc,frames):
    """Change one label with the same total and a strict Q gain at every width."""
    rows=doc['auxiliary']['rowsets']['4']
    valid=set.intersection(*(v[0] for v in frames.values()))
    def dominates(a,b):
        for k,(edges,letters) in frames.items():
            x,y=letters[a],letters[b]
            if plus(x)!=plus(y):return False
            if set(plus(x))!={k}:return False
            if sum(d.get(k,0) for d in y[::2])<=sum(d.get(k,0) for d in x[::2]):
                return False
        return True
    improved={(a,b) for a in frames[1][1] for b in frames[1][1] if a!=b and dominates(a,b)}
    ans=[]
    for i,r in enumerate(rows):
        for j,v in enumerate(r):
            for a,b in sorted(improved):
                if a!=v:continue
                s=r[:j]+b+r[j+1:]
                if all(any(t in valid for t in zip(s,p)) for m,p in enumerate(rows) if i!=m):
                    ans.append((r,s))
    return ans


def ratios(doc,blocks,plain,frames):
    """Evaluate the role ratios for anchors and targets before any changes."""
    params=doc['scheme']
    joint=lists(doc,frames,False)
    codes={w:[(tuple(zip(w,r)),estimate(p)) for r,p in d.items()] for w,d in joint.items()}
    local=[{s:estimate(p) for s,p in row.items()} for row in blocks]
    fronts=Counter()
    for i,j in params['rows']:
        for s,v in local[i].items():fronts[s]+=v*estimate(plain[j])
    contexts=sorted({(s[0],s[1][0]) for s in fronts if len(s)==2})
    completion={s:fronts[s,] for s in TYPES}
    for s,k in contexts:
        value=sum(m*prod(fronts[s,q] for q in seq) for seq,m in codes[(k,)*4])
        completion[s]+=value**.25
    delta=params['denominator']
    gamma={k:v/delta for k,v in enumerate(params['prices'],1)}
    d=Counter()
    for n,j,*w in params['right']:
        for seq,v in codes[tuple(w)]:
            d[seq[j]]+=n/delta*v*prod(completion[s]/gamma[s[0]] for i,s in enumerate(seq) if i!=j)
    tails=[sum(v*prod(d[s] for s in seq) for seq,v in row.items()) for row in local]
    target=Counter()
    for i,j in params['rows']:
        for s,v in local[i].items():target[s]+=v*tails[j]
    for stage,values in enumerate([fronts,target]):
        for s,k in contexts:
            yield stage,s,k,values[s,(k,1)]/values[s,(k,0)]


def trial(aux,frame,r):
    def score(y):
        a,b,c,d=map(estimate,y)
        return b+d+r*(a+c)
    first={t:score(x) for t,x in frame[1].items()}
    flips={t:first[u] for t,u in aux['flip'].items()}
    options={1:first}
    for n in range(2,6):
        left={**options[n-1],'*':1}
        options[n]={a:sum(left[x]*flips[y] for x,y in q) for a,q in aux['binary'].items()}
    words=['ZVAB' if w=='NVAB' else w for w in aux['rowsets']['4']]
    def value(sizes):
        z=sum(prod(options[h][t] for h,t in zip(sizes,w)) for w in words)
        return z**(1/sum(sizes))
    return max((value(a),a) for a in product(range(1,6),repeat=4))


def solve(doc,prepared,folder):
    blocks,plain,frames=prepared
    edits=changes(doc,frames)
    check(('NVAB','ZVAB') in edits,'single change screen')
    print('screen',edits,flush=True)
    folder.mkdir(exist_ok=True,parents=True)
    counts=Counter()
    for branch,s,k,ratio in ratios(doc,blocks,plain,frames):
        key=(k,round(ratio,12),doc['auxiliary'],frames[k][1])
        fingerprint=sha256(json.dumps(key,sort_keys=True).encode()).hexdigest()
        path=folder/(fingerprint+'.json')
        if not path.is_file():
            v,shape=trial(doc['auxiliary'],frames[k],ratio)
            tmp=path.with_suffix('.part')
            tmp.write_text(json.dumps([v,shape])+'\n')
            tmp.replace(path)
        value,shape=json.loads(path.read_text())
        counts[branch,k,tuple(shape)]+=1
        check(tuple(shape)==normal(k,s[0],branch),f'selection {branch}, {s}, {k}, {shape}')
    for k,v in sorted(counts.items()):print(k,v)
    print('verified selections',sum(counts.values()))


if __name__=='__main__':
    doc=inputs()
    solve(doc,prepare(doc),Path(sys.argv[1]))
