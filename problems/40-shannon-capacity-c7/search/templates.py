#!/usr/bin/env python3
"""Regenerate both families by exact optimization on a small candidate list.

Search choices have no role in the independent checkers. Intermediate
solutions are cached by the ordered vertices, weights and conflict edges.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import prod
from pathlib import Path
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify import DATA, read, check, indices
from renewal import family, ordinary

WIDTH=(40,80,55)*2
DEN=10**30
POINT=3258841400000000000000000000000


def projected(g):
    base={r[:3]+r[7:] for r in g.final}
    check(len(base)==625,'projection changed')
    return base


def cost(g,r,charges):
    return prod(g.weights[t] if t>=0 else charges[-t] for t in r)


def weight(g,r,n=POINT,d=DEN):
    h=-sum(a for a in r if a<0)
    return prod(g.weights[a] for a in r if a>=0)*n**h*d**(175-h)


def ids(g,r):
    return [g.tokens.index(t) if t>=0 else -1 for t in r]


def alphabet(g,terms):
    rows=set()
    for line in terms:
        check(len(line)==6 and all(t==-1 or 0<=t<len(g.tokens) for t in line),'pool index')
        v=tuple(-w if t==-1 else g.tokens[t] for w,t in zip(WIDTH,line,strict=True))
        check(all(x<0 or g.widths[x]==w for x,w in zip(v,WIDTH,strict=True)),'pool lengths')
        check(-sum(min(x,0) for x in v)<=175,'hole budget')
        rows.add(v)
    return rows


def graph(g,vertices):
    adj=[0]*len(vertices)
    for i,j in combinations(range(len(vertices)),2):
        if not any(min(x,y)>=0 and g.apart(x,y) for x,y in zip(vertices[i],vertices[j],strict=True)):
            adj[i]|=1<<j
            adj[j]|=1<<i
    return adj


def components(mask,adj):
    while mask:
        part=active=mask&-mask
        mask^=part
        while active:
            bit=active&-active
            active^=bit
            new=adj[bit.bit_length()-1]&mask
            part|=new
            active|=new
            mask^=new
        yield part


def optimum(adj,values,vertices,folder):
    @cache
    def solve(m):
        if not m:
            return 0,0
        parts=list(components(m,adj))
        if len(parts)>1:
            answers=[solve(s) for s in parts]
            return sum(x for x,y in answers),sum(y for x,y in answers)
        i=max(indices(m),key=lambda x:((m&adj[x]).bit_count(),values[x],x))
        rem=m^(1<<i)
        score,choice=solve(rem&~adj[i])
        added=score+values[i],choice|(1<<i)
        if values[i]>sum(values[j] for j in indices(m&adj[i])):
            return added
        return max(added,solve(rem))

    parts=list(components((1<<len(adj))-1,adj))
    fingerprint=sha256(repr((vertices,adj,[hex(n) for n in values])).encode()).hexdigest()
    work=folder/fingerprint
    work.mkdir(parents=True,exist_ok=True)
    chosen=0
    for i,m in enumerate(parts):
        f=work/(str(i)+'.json')
        if f.is_file():
            choice=int(f.read_text())
            check(choice&m==choice and all(not choice&adj[t] for t in indices(choice)),
                  'invalid component checkpoint')
        else:
            score,choice=solve(m)
            check(sum(values[j] for j in indices(choice))==score,'subproblem sum')
            f.with_suffix('.part').write_text(str(choice)+'\n')
            f.with_suffix('.part').replace(f)
        chosen|=choice
    print('components',len(parts),'largest',max(m.bit_count() for m in parts),
          'new subproblems',solve.cache_info().misses,flush=True)
    return sorted(vertices[j] for j in indices(chosen))


def lines(rows):
    return '[\n      '+',\n      '.join(str(u) for u in rows)+'\n    ]'


def serialize(parts,report):
    body='{\n    "filler175": '+lines(parts['filler175'])+',\n    "rows": '+lines(parts['rows'])+'\n  }'
    res=json.dumps(report,indent=2).replace('\n','\n  ')
    return '{\n  "instructions": '+body+',\n  "result": '+res+'\n}\n'


def main(folder):
    d=read(DATA/'code.json.gz')
    g=ordinary(d,read(DATA/'verified.json')['side_counts'])
    recipes=read(HERE/'pool.json')
    base=projected(g)
    choices=base|alphabet(g,recipes['openings'])
    check(len(choices)==641,'initial pool')
    vertices=sorted(choices)
    adj=graph(g,vertices)
    seed=optimum(adj,[weight(g,r) for r in vertices],vertices,folder)
    check(len(seed)==433,'seed size')
    selected=tuple(g.tokens[i] for i in (17,25,88))
    # One 175-letter fibre can be used as a joint filler.
    use=[r[3:] for r in seed if r[:3]==selected]
    check(len(use)==21 and all(min(t)>=0 for t in use),'filler extraction')
    print('seed',len(seed),'filler',len(use),sum(cost(g,r,{}) for r in use),flush=True)
    for key,group in [('direct','direct'),('templates','repeated')]:
        choices.update(alphabet(g,recipes[group]))
        vertices=sorted(choices)
        adj=graph(g,vertices)
        print(key,'vertices',len(vertices),'edges',sum(x.bit_count() for x in adj)//2,flush=True)
        pick=optimum(adj,[weight(g,r) for r in vertices],vertices,folder)
        parts=dict(filler175=sorted(ids(g,r) for r in use),rows=sorted(ids(g,r) for r in pick))
        report=family(g,parts)
        target=folder/(key+'.json')
        target.write_text(serialize(parts,report))
        official=read(DATA/target.name)
        print(key,len(pick),'direct',report['lower'],'root',report['renewal']['lower'],
              'same rows',parts['rows']==official['instructions']['rows'],
              'same filler',parts['filler175']==official['instructions']['filler175'],flush=True)
        check(report==official['result'],'population or coefficient mismatch')
        check(target.read_bytes()==(DATA/target.name).read_bytes(),'tie choice mismatch')


if __name__=='__main__':
    main(Path(sys.argv[1]))
