"""Upper comparison for the fixed menu of 668 product rows.

This upper comparison concerns an explicitly restricted generator only.
The graph is rebuilt afresh. Distinct maximal independent sets in every
component are enumerated, and every weight is compared to the claimed
polynomial on a *closed interval*, with integer arithmetic.
"""
from collections import Counter,defaultdict
from itertools import combinations
import json
from math import prod
from pathlib import Path
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from verify import DATA, Grammar, check, read, indices

WIDTH=(40,80,55,40,80,55)
HS=(0,40,80,175)


def candidates(g,extra):
    take={t:g.tokens.index(t) for t in g.tokens}
    base={tuple(take[x] for x in v[:3]+v[-3:]) for v in g.final}
    check(len(base)==625,'projection')
    pool=sorted(base|{tuple(r) for group in extra.values() for r in group})
    check(len(pool)==668,'number of candidates')
    weights=[]
    for r in pool:
        check(all(t==-1 or type(t) is int and 0<=t<len(g.tokens) and g.widths[g.tokens[t]]==w
                  for w,t in zip(WIDTH,r,strict=True)),'lengths')
        h=sum(w for w,t in zip(WIDTH,r,strict=True) if t==-1)
        value=prod(g.weights[g.tokens[i]] for i in r if i!=-1)
        check(value>0 and h in HS,'candidate mass')
        weights.append(tuple(value if h==a else 0 for a in HS))
    return pool,weights


def conflicts(g,pool):
    # Each excluded candidate lacks a witness on every specified column.
    columns=[]
    for col in zip(*pool,strict=True):
        positions=defaultdict(int)
        for i,t in enumerate(col):
            positions[t]|=1<<i
        columns.append({u:sum(m for v,m in positions.items()
                              if u<0 or v<0 or not g.apart(g.tokens[u],g.tokens[v]))
                        for u in positions})
    adj=[]
    for i,row in enumerate(pool):
        mask=(1<<len(pool))-1
        for t,col in zip(row,columns,strict=True):
            mask&=col[t]
        check(mask>>i&1,'self intersection')
        adj.append(mask^(1<<i))
    return adj


def split(adj):
    todo=set(range(len(adj)))
    while todo:
        group=[min(todo)]
        todo.remove(group[0])
        for i in group:
            take=set(indices(adj[i]))&todo
            group.extend(sorted(take))
            todo-=take
        yield sum(1<<j for j in group)


def maximal(adj,mask):
    # Independent sets are cliques in the complement. X consists of vertices
    # already offered. If X is nonempty, a set without extensions in P need
    # not be maximal in the component.
    def run(used,P,X):
        if not (P|X):
            yield used
            return
        if not P:return
        pivot=min(indices(P|X),key=lambda q:(P&(adj[q]|(1<<q))).bit_count())
        for i in indices(P&(adj[pivot]|(1<<pivot))):
            bit=1<<i
            nb=adj[i]|bit
            yield from run(used|bit,P&~nb,X&~nb)
            P^=bit
            X|=bit
    yield from run(0,mask,0)


def trial(direct,repeat,pool,weights,adj):
    def choice(doc):
        active=set(map(tuple,doc['instructions']['rows']))
        M=sum(1<<i for i,r in enumerate(pool) if r in active)
        check(M.bit_count()==len(active) and all((adj[i]&M)==0 for i in indices(M)),
              'not an independent choice')
        return M
    first,second=map(choice,(direct,repeat))
    a=int(repeat['result']['renewal']['lower'].replace('.',''))
    scale=10**36
    low=[a**h*scale**(175-h) for h in HS]
    high=[(a+1)**h*scale**(175-h) for h in HS]
    fill=[int(direct['result']['fillers'].get(str(h),1)) for h in HS]
    at=[32588414**h * 10**(7*(175-h)) for h in HS]
    def dot(s,t):
        return sum(x*y for x,y in zip(s,t,strict=True))
    def coeff(m):
        return tuple(sum(weights[i][k] for i in indices(m)) for k in range(len(HS)))
    def compare(x,y):
        deltas=[c-d for c,d in zip(x,y,strict=True)]
        return sum(n*(l if n>=0 else h) for n,l,h in zip(deltas,low,high,strict=True))
    report=Counter()
    report.update(vertices=len(pool),edges=sum(x.bit_count() for x in adj)//2)
    for part in split(adj):
        compsize=part.bit_count()
        report['components']+=1
        report['largest']=max(report['largest'],compsize)
        p,q=coeff(first&part),coeff(second&part)
        seen=set()
        for x in maximal(adj,part):
            check(not any(x&adj[i] for i in indices(x)),'incompatible')
            check(sum(1 for i in indices(part&~x) if not x&adj[i])==0,'non-maximal')
            check(x not in seen,'repeated state')
            seen.add(x)
            c=coeff(x)
            report['maximal_sets']+=1
            if dot(p,fill)<dot(c,fill):report['better_direct']+=1
            if dot(q,at)<dot(c,at):report['better_fixed_price']+=1
            if compare(q,c)<0:report['undecided_or_better_root']+=1
            if q!=c and compare(q,c)==0:report['different_ties']+=1
        check(second&part in seen and first&part in seen,'selection not maximal')
    check(367*scale**5 < a**5 and (a+1)**5 < 368*scale**5,'nonintegral block root')
    print(json.dumps(report,indent=2),flush=True)
    check(not report['better_direct'] and not report['better_fixed_price'] and
          not report['undecided_or_better_root'],
          'optimality of the recursive choice')
    return report


if __name__=='__main__':
    doc=read(DATA/'code.json.gz')
    sides=read(DATA/'verified.json')['side_counts']
    g=Grammar(sides,doc['switches'],doc['variants'],doc['links'],doc['copies'])
    active,weights=candidates(g,read(DATA.parent/'search/pool.json'))
    adj=conflicts(g,active)
    report=trial(read(DATA/'direct.json'),read(DATA/'templates.json'),active,weights,adj)
    print('PASS restricted comparison')
